'use strict';
// Add --native to check the generated word kernel and the C++ CLI with UBSan.
const assert=require('node:assert/strict');
const cp=require('node:child_process'),fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const R=require('../src/errors'),emit=require('../src/emit');
const native=process.argv.includes('--native');
const dir=native?fs.mkdtempSync(path.join(os.tmpdir(),'raptor-storage-')):null;
const max=(1n<<63n)-1n,invalid='InvalidError';
let programs=0,vmCases=0,nativeCases=0;

// Call _try directly so retrying every input in GMP cannot hide broken packing.
// Check both neighbours and the uncommitted output slot on a rejected call.
function harness(cases){
  const checks=cases.map(([args,want],i)=>{
    const fits=typeof want==='bigint'&&want<=max;
    return `    {
        int64_t slot[] = {314159, -1234567, 271828};
        bool ok = raptor_run_try(${args.join(', ')}, &slot[1]);
        if (ok != ${fits} || slot[0] != 314159 || slot[2] != 271828 ||
            slot[1] != ${fits?want:-1234567}) return ${i+1};
    }`;
  });
  return `
#undef main
int main(int argc, char **argv) {
    if (argc > 1) return program_main(argc, argv);
${checks.join('\n')}
    return 0;
}
`;
}

function check(source,shape,cases){
  const result=emit(source);
  assert.ok(result.ok,source+'\n'+result.message);
  assert.equal(result.fast,true,source);
  const kernel=result.code.match(/static inline bool raptor_run_try\([^]*?\n}/)?.[0];
  assert.ok(kernel,source);
  shape(kernel);
  programs++;
  if(native){
    fs.writeFileSync(path.join(dir,'check.cpp'),'#define main program_main\n'+result.code+harness(cases));
    cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O2','-fsanitize=undefined',
      '-fsanitize-undefined-trap-on-error','check.cpp','-pthread','-lgmpxx','-lgmp','-o','check'],{cwd:dir});
    const run=cp.spawnSync(path.join(dir,'check'),[],{encoding:'utf8',timeout:10000});
    assert.equal(run.status,0,source+'\nword case '+run.status+' '+(run.signal||run.stderr));
  }
  for(const [args,want] of cases){
    const label=source+'\ninputs '+args.join(', ');
    const vm=R.run(source,args.map(String));
    assert.equal(vm.ok?vm.value:vm.code,want,label);
    vmCases++;
    if(!native)continue;
    const run=cp.spawnSync(path.join(dir,'check'),args.map(String),{encoding:'utf8',timeout:10000});
    if(run.error)throw run.error;
    assert.deepEqual([run.status,run.stdout,run.stderr],
      typeof want==='bigint'?[0,want+'\n','']:[1,'',want+'\n'],label);
    nativeCases++;
  }
}

const packed=(kernel,shape)=>{
  assert.match(kernel,shape);
  assert.equal(kernel.match(/\/\/ packed storage/g)?.length,1);
};
const unpacked=kernel=>assert.doesNotMatch(kernel,/packed storage/);
try{
  // Read back every bit in order, including the two neighbours of each byte
  // boundary. The last two valid calls force a retry after the packed reads.
  const bits=(i,v,base=0n)=>{
    const xs=Array(17).fill(1);
    xs[0]=xs[7]=xs[9]=0;
    xs[i]=v;
    return [[i,v,base],base+BigInt(parseInt(xs.join(''),2))];
  };
  check(`def flags(i: Int(0, 16), v: Bit, base: int):
    xs: Bits(17) = 1
    xs[0] = 0
    xs[7] = 0
    xs[9] = 0
    xs[i] = v
    total = 0
    for b in xs:
        total = 2 * total + b
    return base + total`,k=>packed(k,/uint8_t \w+\[3\];/),[
    ...Array.from({length:17},(_,i)=>[bits(i,0),bits(i,1)]).flat(),
    bits(0,1,max),bits(16,0,max),[[-1,0,0],invalid],[[17,0,0],invalid],[[0,2,0],invalid]
  ]);

  // A non-power-of-two signed domain must use offsets and preserve the
  // other nibble in each byte. Include a partial last byte.
  const signed=(i,v)=>{
    const xs=Array(17).fill(-2);
    xs[i]=v;
    return [[i,v],BigInt(xs.reduce((s,x,j)=>s+(j+1)*x,0))];
  };
  check(`def weighted(i: Int(0, 16), v: Int(-5, 3)):
    xs: Array(Int(-5, 3), 17) = -2
    xs[i] = v
    total = 0
    for j in range(17):
        total += (j + 1) * xs[j]
    return total`,k=>packed(k,/uint8_t \w+\[9\];/),[
    ...[0,1,2,15,16].flatMap(i=>[-5,0,3].map(v=>signed(i,v))),
    [[1,-6],invalid],[[1,4],invalid]
  ]);

  // Different fields of the same row are live across each write. Use a
  // decimal checksum independent of the compiler's binary layout.
  const pixel=(i,v)=>{
    const rows=Array.from({length:9},()=>({r:7,g:2,b:3,a:1,bias:5}));
    rows[i].r=v;
    rows[8].a=0;
    rows[0].g=3;
    return [[i,v],BigInt(rows.reduce((s,p,j)=>s+(j+1)*(10000*p.r+1000*p.g+100*p.b+10*p.a+p.bias),0))];
  };
  check(`record RGB:
    r: UInt(3)
    g: UInt(2)
    b: UInt(2)
record Pixel:
    rgb: RGB
    alpha: Bit
    bias: Int(5, 5)
def shade(i: Int(0, 8), v: UInt(3)):
    a: Array(Pixel, 9) = Pixel(RGB(7, 2, 3), 1, 5)
    a[i].rgb.r = v
    a[8].alpha = 0
    a[0].rgb.g = 3
    total = 0
    for j in range(9):
        total += (j + 1) * (a[j].rgb.r * 10000 + a[j].rgb.g * 1000 + a[j].rgb.b * 100 + a[j].alpha * 10 + a[j].bias)
    return total`,k=>{
    packed(k,/uint8_t \w+\[9\];/);
    assert.match(k,/7ULL << 5/);
    assert.match(k,/3ULL << 3/);
    assert.match(k,/1ULL << 0/);
  },[pixel(0,0),pixel(1,3),pixel(7,7),pixel(8,1),[[9,1],invalid],[[3,8],invalid]]);

  check(`def constant(i: Int(0, 16), v: Int(7, 7)):
    xs: Array(Int(7, 7), 17) = 7
    xs[i] = v
    return sum(xs) + xs[i]`,k=>{
    unpacked(k);
    assert.doesNotMatch(k,/\[|std::vector|std::fill_n/);
  },[[[0,7],126n],[[16,7],126n],[[0,6],invalid],[[17,7],invalid]]);

  // Four different lane widths with nonzero origins. Each weighted
  // contribution is nonnegative. A final overflow must trigger retry.
  check(`def mixed(base: int):
    x: Bits(16) = 1
    y: Array(Int(3,6), 16) = 4
    z: Array(Int(8,19), 16) = 18
    w: Array(Int(2,2), 16) = 2
    total = base
    for j in range(16):
        total += (j+1)*(x[j] + 2*y[j] + z[j] + w[j])
    return total`,k=>assert.match(k,/bounded storage sum/),
    [0n,max-3944n,max-3943n,-max].map(b=>[[b],b+3944n]));

  // Heap storage begins above 1024 physical bytes.
  check(`def large(i: Int(0, 8192), v: Bit):
    xs: Bits(8193) = 1
    xs[i] = v
    return xs[0] * 100 + xs[8191] * 10 + xs[8192]`,
    k=>packed(k,/std::vector<uint8_t> \w+\(1025,/),
    [[[0,0],11n],[[8191,0],101n],[[8192,0],110n],[[8192,1],111n]]);

  // A row wider than one machine word keeps both ordinary columns.
  check(`record Wide:
    hi: QWord
    lo: Bit
def sample(i: Int(0, 8), v: Bit):
    xs: Array(Wide, 9) = Wide(23, 0)
    xs[i].lo = v
    return xs[0].lo + xs[i].hi + xs[8].lo`,k=>{
    unpacked(k);
    assert.match(k,/uint64_t \w+\[9\];/);
    assert.match(k,/uint8_t \w+\[9\];/);
  },[[[0,1],24n],[[1,1],23n],[[8,1],24n]]);

  // A helper takes an ordinary pointer to every element.
  check(`def at(xs: Bits(17), i: Int(0, 16)):
    return xs[i]
def through(i: Int(0, 16), v: Bit):
    xs: Bits(17) = 1
    xs[i] = v
    return at(xs, i)`,k=>{
    unpacked(k);
    assert.match(k,/uint8_t \w+\[17\];/);
  },[[[0,1],1n],[[7,0],0n],[[16,0],0n]]);
}finally{if(dir)fs.rmSync(dir,{recursive:true,force:true})}
console.log('PASS',programs,'storage kernels,',vmCases,'VM cases,',nativeCases,'native cases');
