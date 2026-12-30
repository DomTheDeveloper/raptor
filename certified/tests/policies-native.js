'use strict';
// With --native also exercise the standalone C++17 executable, including its
// GMP fallback and the validation performed before the first operation.
const assert=require('node:assert/strict');
const cp=require('node:child_process'),fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const R=require('../src/errors'),engine=require('../src/engine'),VM=require('../src/vm'),emit=require('../src/emit');
const native=process.argv.includes('--native');
const dir=native?fs.mkdtempSync(path.join(os.tmpdir(),'raptor-policies-')):null;
const invalid='InvalidError',max64=(1n<<64n)-1n,huge=1n<<150n;
let programs=0,vmCases=0,nativeCases=0;

// Exercise both generated arithmetic paths directly. Use the normal CLI for
// invalid inputs since the exact kernel itself has a typed input contract.
const byteHarness=`
#undef main
int main(int argc, char **argv) {
  if (argc != 1) return program_main(argc, argv);
  for (int64_t a = 0; a < 256; ++a) {
    for (int64_t b = 0; b < 256; ++b) {
      const int64_t expected = a + b > 255 ? 0 : a + b;
      int64_t word = -1;
      if (!raptor_run_try(a, b, &word) || word != expected) return 1;
      const auto exact = raptor_run_exact(Z(a), Z(b));
      if (!exact || exact.value != expected) return 2;
    }
  }
  return 0;
}
`;

function check(source,cases,allBytes=false){
  const output=emit(source);
  assert.ok(output.ok,source+'\n'+output.message);
  const code=engine.compile(source);
  programs++;
  if(allBytes){
    assert.equal(output.fast,true,'Reset(u8) needs the native word path');
    for(let a=0;a<256;a++)for(let b=0;b<256;b++){
      assert.equal(VM.execute(code,[a,b]).value,BigInt(a+b>255?0:a+b),'Reset '+a+' + '+b);
      vmCases++;
    }
  }
  if(native){
    const cpp=allBytes?'#define main program_main\n'+output.code+byteHarness:output.code;
    fs.writeFileSync(path.join(dir,'program.cpp'),cpp);
    cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-fsanitize=undefined',
      '-fsanitize-undefined-trap-on-error','program.cpp','-pthread','-lgmpxx','-lgmp','-o','program'],{cwd:dir});
    if(allBytes){
      cp.execFileSync(path.join(dir,'program'));
      nativeCases+=256*256;
    }
  }
  for(const [args,expected] of cases){
    const label=source+'\ninputs '+args.join(', ');
    const vm=R.describe(VM.execute(code,args));
    assert.equal(vm.ok?vm.value:vm.code,expected,label);
    vmCases++;
    if(!native)continue;
    const run=cp.spawnSync(path.join(dir,'program'),args.map(String),{encoding:'utf8',timeout:10000});
    if(run.error)throw run.error;
    assert.deepEqual([run.status,run.stdout,run.stderr],
      vm.ok?[0,vm.value+'\n','']:[1,'',vm.code+'\n'],label);
    nativeCases++;
  }
}

const reset='policy Reset(x, lo, hi) = lo\n';
const middle='policy Middle(x, lo, hi) = lo + (hi - lo) / 2\n';
const opposite='policy Opposite(x, lo, hi) = hi if x < lo else lo\n';
const project=(xs,lo,hi,f)=>xs.map(x=>[[x],x<lo||x>hi?f(x):x]);
try{
  // Overflow returns zero even when ordinary modular arithmetic would not.
  check(reset+'def add(x: u8, y: u8) -> Reset(u8):\n    return x + y',[
    [[0,0],0n],[[245,10],255n],[[246,10],0n],[[255,255],0n],
    [[-1,0],invalid],[[256,0],invalid],[[0,256],invalid]
  ],true);
  // In particular, an overflowing 64-bit add must not saturate to UINT64_MAX.
  check(reset+'def add(x: u64, y: u64) -> Reset(u64):\n    return x + y',[
    [[0n,0n],0n],[[max64,0n],max64],[[max64-1n,1n],max64],
    [[max64,1n],0n],[[max64,2n],0n],[[max64,max64],0n],[[1n<<63n,1n<<63n],0n],
    [[-1n,0n],invalid],[[max64+1n,0n],invalid],[[0n,huge],invalid]
  ]);
  const signed=[-huge,-max64,-9n,-8n,-7n,-1n,0n,1n,2n,3n,4n,max64,huge];
  check(middle+'def project(x: int) -> Middle(Int(-8, 3)):\n    return x',
    project(signed,-8n,3n,()=>-3n));
  check(opposite+'def project(x: int) -> Opposite(Int(-8, 3)):\n    return x',
    project(signed,-8n,3n,x=>x< -8n?3n:-8n));
  // The first addition is already subject to the shared operand policy.
  check(middle+'type Sample = Middle(u8)\ndef mix(a: Sample, b: Sample):\n    return (a + b) / 2',[
    [[0,0],0n],[[245,10],127n],[[246,10],63n],[[255,255],63n],[[256,0],invalid]
  ]);
  // A policy on the final result alone leaves all intermediate values exact.
  check(middle+'def mix(a: u8, b: u8) -> Middle(u8):\n    return (a + b) / 2',[
    [[0,0],0n],[[245,10],127n],[[246,10],128n],[[255,255],255n]
  ]);
  // The policy mentions x in its condition. The original pop must still
  // execute exactly once, leaving one item for both paths of the conversion.
  check(opposite+'def once(x: int):\n    xs = [7, x]\n    y: Opposite(Int(-8, 3)) = pop(xs)\n'+
    '    return len(xs) * 1000 + y',[
      [[-9],1003n],[[-8],992n],[[0],1000n],[[3],1003n],[[4],992n],[[huge],992n]
    ]);
  // An implicit Result still propagates division by zero. An explicit ?
  // also checks the exact quotient before the overflow policy can reset it.
  const division=reset+'def divide(x: Reset(i8), y: Reset(i8)) -> Result(Reset(i8)):\n    return ';
  const common=[[[1,0],'DivideByZeroError'],[[-128,0],'DivideByZeroError'],[[-128,1],-128n],
    [[-127,-1],127n],[[-9,2],-4n],[[128,1],invalid]];
  check(division+'x / y',[...common,[[-128,-1],-128n]]);
  check(division+'(x / y)?',[...common,[[-128,-1],'OverflowError']]);
  assert.equal(R.check(division+'(x / y) + 1').code,'DivideByZeroError');
}finally{if(dir)fs.rmSync(dir,{recursive:true,force:true})}
console.log('PASS',programs,'arithmetic policy programs,',vmCases,'VM cases,',nativeCases,'native cases');
