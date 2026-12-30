'use strict';
// Compile real scalar entries. Compare every input in the smaller domains
// against a remainder computed independently in C++, including both endpoints.
const assert=require('node:assert/strict'),cp=require('node:child_process');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const engine=require('../src/engine'),fast=require('../src/fast');

// For m = 1023 these two inputs really land in the same 11-bit bucket.
// They have distinct residues, so the index is sound only for equal answers.
const collision=2064*1023+510;
const bucket=x=>Math.imul(x,4198405)>>>21;
assert.equal(bucket(collision),bucket(511));
assert.notEqual(bucket(collision-1023),bucket(511));
const cases=[
  // modulus, inclusive upper bound, expected shift or null for ordinary %, optional merge
  [37,1000000,26],[400,1000000,23],[720,1000000,22],
  [1023,2064*1023-1,21],[1023,collision,null],[1023,collision,21,true],
  [256,1000000,null],[400,2**32-1,null],[37,2**32,null]
];
const code=['#include <cassert>','#include <cstdint>'],tests=[];
for(const [i,[m,hi,shift,merge]] of cases.entries()){
  const pivot=m===1023?510:1;
  const replacement=merge?511:m===1023?510:-1;
  const source=`def query(a: int[1..${hi}]):
    var v = a % ${m}
    if v == ${pivot}:
        return ${replacement}
    return v`;
  const name='raptor_range'+i;
  const fn=fast(engine.compile(source),name);
  const index=fn.match(/foldResult = recurrenceTable\[(.*)\];/)?.[1];
  assert.ok(index,source);
  if(shift===null){
    assert.ok(index.includes(' % '+m+'u'),index);
    assert.ok(index.includes(hi<2**32?'uint32_t(':'uint64_t('),index);
  }else{
    assert.ok(index.includes(' * '+Math.ceil(2**32/m)+'u) >> '+shift+')'),index);
  }
  code.push(fn);
  tests.push(`{
    constexpr int64_t hi=${hi}LL;
    auto check=[](int64_t x){
      int64_t out=-99;
      const int64_t r=x%${m};
      assert(${name}_try(x,&out));
      assert(out==(r==${pivot}?${replacement}:r));
    };
    for(int64_t x=1;x<=${Math.min(hi,collision)};x++)check(x);
    for(int64_t x=hi-2*${m};x<=hi;x++)check(x);
    int64_t out=-99;
    const int64_t bad[]={INT64_MIN,-1,0,hi+1,hi+4294967296LL,INT64_MAX};
    for(auto x:bad)assert(!${name}_try(x,&out)&&out==-99);
    assert(!${name}_try(hi,nullptr));
  }`);
}
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-cover-'));
try{
  const exe=path.join(tmp,'verify');
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-fsanitize=undefined',
    '-fsanitize-undefined-trap-on-error','-x','c++','-','-o',exe],
    {input:[...code,'int main(){',...tests,'}'].join('\n')});
  cp.execFileSync(exe);
  console.log('PASS',cases.length,'range covers, collisions, and fallback domains (UBSan trap)');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
