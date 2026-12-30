'use strict';
// Verify direct division and the reciprocal fallback against the original
// expression. Zero is legal only when admitted by the source contract.
const assert=require('node:assert/strict'),cp=require('node:child_process');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const E=require('../src/engine'),emit=require('../src/fast');
const units=['#include <stdint.h>','#include <cassert>'],tests=['int main(){'];
const cases=[[1,1000000,256],[0,4095,256],[17,8192,37],[1,1073741822,2],[1,8388352,256]];
for(const [i,[lo,hi,m]] of cases.entries()){
  const source=`halt def rounded(x: int[${lo}..${hi}], y: int[0..4294967295]) -> int:
    var d = y % ${m} + 1
    return (x + d - 1) / d`;
  const name='raptor_ceil'+i,call=name+'_try';
  const code=emit(E.compile(source),name);
  assert.equal(code.includes('quotient = 1u + (uint32_t('),lo>0,source);
  assert.ok(code.includes('reciprocals[]'));
  units.push(code);
  tests.push(`{
    auto check=[](int64_t x,int64_t y){
      int64_t out=-1;
      const int64_t d=y%${m}+1;
      assert(${call}(x,y,&out) && out==(x+d-1)/d);
    };
    for(int64_t y=0;y<${m};++y) {
      for(int64_t x=${lo};x<=${Math.min(hi,8192)};++x)check(x,y);
      for(int64_t x=${hi}-512;x<=${hi};++x)check(x,y);
    }
    check(${hi},4294967295LL);
    int64_t out=-1;
    const int64_t bad[]={INT64_MIN,${lo-1}LL,${hi+1}LL,4294967297LL,INT64_MAX};
    for(int64_t x:bad)assert(!${call}(x,1,&out) && out==-1);
    assert(!${call}(${lo},-1,&out) && !${call}(${lo},4294967296LL,&out) && out==-1);
    assert(!${call}(${lo},0,nullptr));
  }`);
}
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'ceil-divide-'));
try{
  const bin=path.join(dir,'test'),cxx=process.env.CXX||'g++';
  cp.execFileSync(cxx,['-std=c++17','-O2','-march=native','-fsanitize=undefined',
    '-fsanitize-undefined-trap-on-error','-x','c++','-','-o',bin],{input:[...units,...tests,'}'].join('\n')});
  cp.execFileSync(bin);
  console.log('PASS bounded ceiling division, rejection and null output',cxx);
}finally{fs.rmSync(dir,{recursive:true,force:true})}
