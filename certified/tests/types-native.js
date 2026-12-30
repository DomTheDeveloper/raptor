'use strict';
// Add --native for a C++17 executable per example, with GMP and UBSan.
const assert=require('node:assert/strict');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path'),cp=require('node:child_process');
const R=require('../src/errors'),emit=require('../src/emit');
const standalone=require('../src/standalone'),columns=require('../src/columns');
const native=process.argv.includes('--native');
const dir=native?fs.mkdtempSync(path.join(os.tmpdir(),'raptor-types-')):null;
let kernels=0,vmCases=0,nativeCases=0;

function check(declarations,source,name,concrete,cases){
  // Align line numbers while keeping the reference independent of the type pass.
  const typed=declarations.join('\n')+'\n'+source;
  const reference='\n'.repeat(declarations.length)+source.replaceAll(name,concrete);
  const actual=emit(typed),expected=emit(reference);
  assert.ok(expected.ok,expected.message);
  assert.ok(actual.ok,actual.message);
  assert.equal(actual.fast,true,typed);
  assert.equal(actual.code,expected.code,typed);
  kernels++;
  if(name==='Bound'){
    const cli=standalone(typed,false);
    assert.ok(cli?.ok,typed);
    assert.equal(cli.code,standalone(reference,false).code);
    assert.equal(columns(typed,'raptor_delta',0).code,columns(reference,'raptor_delta',0).code);
  }
  if(native){
    fs.writeFileSync(path.join(dir,'program.cpp'),actual.code);
    cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-fsanitize=undefined',
      '-fsanitize-undefined-trap-on-error','program.cpp','-lgmpxx','-lgmp','-o','program'],{cwd:dir});
  }
  for(const [args,want] of cases){
    const result=R.run(typed,args);
    assert.equal(result.ok?result.value:result.code,want,typed);
    vmCases++;
    if(!native)continue;
    const argv=args.map(v=>Array.isArray(v)?'['+v.join(',')+']':String(v));
    const p=cp.spawnSync(path.join(dir,'program'),argv,{encoding:'utf8',timeout:10000});
    assert.deepEqual([p.status,p.stdout,p.stderr],
      typeof want==='bigint'?[0,want+'\n','']:[1,'',want+'\n'],typed);
    nativeCases++;
  }
}

const invalid='InvalidError';
const bound='type Bound = Int(0, 1000)';
try{
  check(['type Pixel = Array(u8, 4)'],'def alpha(rgba: Pixel):\n    return rgba[3]\n','Pixel','u8[=4]',[
    [[[12,24,36,255]],255n],[[[255,255,255,0]],0n],[[[]],invalid],[[[0,1,2]],invalid],
    [[[0,1,2,3,4]],invalid],[[[-1,0,0,0]],invalid],[[[256,0,0,0]],invalid]
  ]);
  check(['type Samples = Buffer(u8, 1024)'],'def total(xs: Samples):\n    return sum(xs)\n','Samples','u8[1024]',[
    [[[]],0n],[[[1,3,5]],9n],[[Array(1024).fill(255)],261120n],[[Array(1025).fill(0)],'CapacityError'],
    [[[-1]],invalid],[[[256]],invalid]
  ]);
  check([bound],'def delta(x: Bound, y: Bound):\n    return x - y\n','Bound','int{0..1000}',[
    [[0,1000],-1000n],[[1000,0],1000n],[[1,1],0n],[[-1,0],invalid],[[0,1001],invalid],
    [['18446744073709551617',1],invalid]
  ]);
  check([bound,'type Pair(T) = Array(T, 2)','type Apply(F, T) = F(T)','type Reading = Apply(Pair, Bound)'],
    'def change(xs: Reading):\n    return xs[0] - xs[1]\n','Reading','int{0..1000}[=2]',[
      [[[0,1000]],-1000n],[[[1000,0]],1000n],[[[5]],invalid],[[[3,2,1]],invalid],
      [[[1001,0]],invalid],[[[1,-1]],invalid]
    ]);
  // A function can return a partially applied constructor for later use.
  check(['def Vector(T: type) -> type:','    return Array(T)','type Header = Vector(u8)(2 + 1)'],
    'def checksum(xs: Header):\n    return sum(xs)\n','Header','u8[=3]',[
      [[[255,255,255]],765n],[[[0,0,0]],0n],[[[1,2]],invalid],[[[1,2,3,4]],invalid],
      [[[0,256,0]],invalid]
    ]);
}finally{if(dir)fs.rmSync(dir,{recursive:true,force:true})}
console.log('PASS',kernels,'equivalent C++ kernels,',vmCases,'VM cases,',nativeCases,'native cases');
