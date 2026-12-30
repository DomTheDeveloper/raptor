'use strict';
// Test both sides of the strict reciprocal-error guard with a live branch.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const os=require('node:os'),cp=require('node:child_process');
const R=require('../src/engine'),fast=require('../src/fast');
const W=1n<<64n,MAX=(W>>1n)-1n;
const cases=[[37n,1n<<47n,true],[3n,MAX,true],[8n,MAX,false],[7n,(1n<<32n)-1n,false]];
for(const d of [7n,17n,101n,1009n,65537n]){
  const e=(W+d-1n)/d*d-W;
  const hi=(W-1n)/e;
  cases.push([d,hi,true],[d,hi+1n,false]);
}
const code=['#include <cstdint>','#include <cassert>','#include <initializer_list>'],tests=[];
for(const [i,[d,hi,used]] of cases.entries()){
  const source=`def reduce(a: int[0..${hi}]):
    if a % ${d} == 1:
        return 8
    return a % ${d}`;
  const name='raptor_case'+i;
  const fn=fast(R.compile(source),name);
  assert.equal(fn.includes('__uint128_t(uint64_t('),used,source);
  code.push(fn);
  tests.push(`{
    auto check=[](int64_t x){
      int64_t result=-1;
      const int64_t r=x % ${d}LL;
      assert(${name}_try(x,&result));
      assert(result==(r==1?8:r));
    };
    constexpr int64_t hi=${hi}LL;
    for(int64_t x:{0LL,1LL,${d-1n}LL,${d}LL,${d+1n}LL,${hi-1n}LL,${hi}LL})check(x);
    uint64_t state=113;
    for(unsigned j=0;j<100000;++j){
      state=state*6364136223846793005ULL+1u;
      check(state%(uint64_t(hi)+1));
    }
    int64_t out=-1;
    assert(!${name}_try(-1,&out) && out==-1);
    assert(!${name}_try(hi,nullptr));
    ${hi<MAX?'assert(!'+name+'_try('+String(hi+1n)+'LL,&out) && out==-1);':''}
  }`);
}
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-low-'));
try{
  const exe=path.join(tmp,'test');
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-fsanitize=undefined',
    '-fno-sanitize-recover=all','-x','c++','-','-o',exe],
    {input:[...code,'int main(){',...tests,'}'].join('\n')});
  cp.execFileSync(exe);
  console.log('PASS',cases.length,'wide remainder domains at reciprocal boundaries (UBSan)');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
