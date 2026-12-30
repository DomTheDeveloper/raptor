'use strict';
// Run once per compiler with CXX. Clang x86-64 selects the reciprocal,
// other targets keep the ordinary remainder in the same generated source.
const assert=require('node:assert/strict'),cp=require('node:child_process');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const E=require('../src/engine'),fast=require('../src/fast'),VM=require('../src/vm');

const cases=[
  // lower bound, upper bound, divisor, selected path, reduction
  [1,1000000,1001,'reciprocal','sum'],
  [1,1000000,1001,'reciprocal','squares'],
  [0,65535,37,'reciprocal','reverse'],
  [0,37,37,'reciprocal','digits'],
  [0,36,37,'ordinary','sum'],
  [17,65535,1024,'ordinary','sum'],
  [0,100,1,'ordinary','sum'],
  // At n=2^31 the rounded-up multiplier for 3 first overestimates
  // the quotient. Accepting equality in the bound would be unsound.
  [0,2147483647,3,'reciprocal','sum'],
  [0,2147483648,3,'ordinary','sum'],
  [0,4294967295,7,'ordinary','sum'],
  // 641 * 6700417 = 2^32+1. This exercises a full-width shift.
  [0,4294967295,641,'reciprocal','digits'],
  [-1,255,37,'reject','sum'],
  [0,4294967296,37,'reject','sum']
];
const witness=1n<<31n;
assert.equal((witness*715827883n)>>31n,witness/3n+1n);
const loops={
  sum:['s += x','x -= 1'],
  squares:['s += x * x','x -= 1'],
  digits:['s += x % 7','x = x / 7'],
  reverse:['s = s * 10 + x % 10','x = x / 10']
};
// Interpret the source loop once per possible residue in BigInt, without
// a closed form, a reciprocal or any calls into the optimizer.
function oracle(kind,x){
  let s=0n;
  while(x>0n){
    if(kind==='digits'){s+=x%7n;x/=7n;}
    else if(kind==='reverse'){s=s*10n+x%10n;x/=10n;}
    else {s+=kind==='sum'?x:x*x;x--;}
  }
  return s;
}
const cpp=['#include <stdint.h>','#include <cassert>'];
const tests=['int main(){'];
let exhaustive=0,sampled=0;
for(const [i,[lo,hi,d,mode,kind]] of cases.entries()){
  const source=`halt def evaluate(n: int[${lo}..${hi}], spare: int[1..50]) -> int:
    var x = n % ${d}
    var s = 0
    while x > 0:
        ${loops[kind].join('\n        ')}
    return s`;
  const fn=E.compile(source),name='raptor_bound'+i,call=name+'_try';
  const code=fast(fn,name);
  assert.ok(code.includes(call),source);
  assert.equal(code.includes('#if defined(__clang__) && defined(__x86_64__)'),mode==='reciprocal',source);
  assert.equal(/const uint64_t foldN = .* >> /.test(code),mode==='reciprocal',source);
  assert.equal(code.includes('const uint64_t foldN = uint32_t(w0) % '+d+'u;'),mode!=='reject',source);
  cpp.push(code);
  const table=Array.from({length:d},(_,r)=>oracle(kind,BigInt(r)));
  // Keep the reference divisor dynamic, so the native compiler cannot
  // turn the oracle into the same constant-division sequence.
  tests.push(`{
    static constexpr int64_t expected[] = {${table.join(',')}};
    volatile int64_t divisor = ${d};
    auto check = [&](int64_t n){
      int64_t out=-1;
      const int64_t r=n%divisor;
      assert(${call}(n,50,&out) && out==(r<0 ? 0 : expected[r]));
    };`);
  const edges=new Set([lo,lo+1,hi-1,hi,0,1,2147483648,4294967295]);
  for(const k of [1,2,Math.floor(hi/(2*d)),Math.floor(hi/d)])
    for(const offset of [-1,0,1])edges.add(k*d+offset);
  for(const n of edges){
    if(n<lo||n>hi)continue;
    const result=VM.execute(fn,[n,1]);
    assert.ok(result.ok,result.message);
    assert.equal(result.value,oracle(kind,BigInt(n)%BigInt(d)),source);
    tests.push(`check(${n}LL);`);
  }
  if(hi<=1000000){
    tests.push(`for(int64_t n=${lo};n<=${hi};++n)check(n);`);
    exhaustive+=hi-lo+1;
  }else{
    tests.push(`for(int64_t j=0;j<65536;++j)check(j*${hi}LL/65535);`);
    sampled+=65536;
  }
  tests.push(`int64_t out=-1;
    assert(!${call}(${lo},1,nullptr));
    assert(!${call}(${lo},0,&out) && out==-1);
    assert(!${call}(${lo},51,&out) && out==-1);
    const int64_t bad[]={INT64_MIN,${lo-1}LL,${hi+1}LL,4294967297LL,INT64_MAX};
    for(int64_t n:bad)assert(!${call}(n,1,&out) && out==-1);
  }`);
}
const temp=fs.mkdtempSync(path.join(os.tmpdir(),'reciprocal-bound-'));
try{
  const exe=path.join(temp,'native'),cxx=process.env.CXX||'g++';
  cp.execFileSync(cxx,['-x','c++','-std=c++17','-O2','-fsanitize=undefined',
    '-fsanitize-undefined-trap-on-error','-','-o',exe],{input:[...cpp,...tests,'}'].join('\n')});
  cp.execFileSync(exe);
  console.log('PASS',cxx,exhaustive,'exhaustive inputs,',sampled,'wide samples, VM edges and rejection guards.');
}finally{fs.rmSync(temp,{recursive:true,force:true})}
