'use strict';
// Run with Node, e.g. CXX=clang++ node certified/tests/column-folds.js
const assert=require('node:assert/strict'),cp=require('node:child_process');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const compile=require('../src/columns');
const period=`halt def turn(a: int[0..999999], b: int[1..1000000]) -> int:
    var x = a % 21
    var y = x % 7 * 3
    if x >= y:
        var d = x - y
        if d > 10:
            return 21 - d
        return d
    var z = y - x
    if z > 10:
        return 21 - z
    return z`;
const triangle=`halt def order(x: int[0..1000000], y: int[0..999999]) -> int:
    var z = x + y
    return z * (z + 1) / 2 + x`;
const cases=[period,triangle,period.replace('return z','return z + 1'),
  triangle.replace('0..1000000','0..1500000000')];
const units=cases.map((src,i)=>compile(src,'raptor_try'+i,i).code);
assert.match(units[0],/const uint32_t phase/);
assert.match(units[0],/uint32_t peak/);
assert.match(units[1],/uint64_t\(base\) \* base/);
assert.match(units[1],/unsigned bad/);
assert.doesNotMatch(units[2],/const uint32_t phase/);
assert.doesNotMatch(units[3],/uint64_t\(base\) \* base/);
const tests=`
#include <cassert>
int main(){
    constexpr size_t n=133;
    uint32_t x[n],y[n];
    int64_t out[n];
    for(size_t start=0;start<1000000;start+=n){
        for(size_t i=0;i<n;++i){
            x[i]=(start+i)%1000000;
            y[i]=(uint64_t(x[i])*7919u+999983u)%1000000u;
        }
        assert(raptor_try1(x,y,out,n));
        for(size_t i=0;i<n;++i){
            int64_t s=x[i]+y[i];
            assert(out[i]==s*(s+1)/2+x[i]);
            ++y[i];
        }
        assert(raptor_try0(x,y,out,n));
        for(size_t i=0;i<n;++i){
            const int m=x[i]%21,d=__builtin_abs(m-m%7*3);
            assert(out[i]==std::min(d,21-d));
            out[i]=-1;
        }
    }
    for(uint32_t invalid : {0u,1000001u,4294967295u}){
        y[n-1]=invalid;
        assert(!raptor_try0(x,y,out,n));
        for(int64_t z:out)assert(z==-1);
    }
    assert(raptor_try0(nullptr,nullptr,nullptr,0));
    assert(!raptor_try0(nullptr,y,out,n));
}`;
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'col-folds-'));
try{
  const bin=path.join(dir,'test'),cxx=process.env.CXX||'g++';
  cp.execFileSync(cxx,['-std=c++17','-O3','-march=native','-fsanitize=undefined',
    '-fsanitize-undefined-trap-on-error','-x','c++','-','-o',bin],
    {input:['#include <stdint.h>','#include <stddef.h>',...units.flatMap(u=>u.match(/^#include .*/gm)),...units,tests].join('\n')});
  cp.execFileSync(bin);
  console.log('PASS column folds, table mismatch, range limits and invalid inputs',cxx);
}finally{fs.rmSync(dir,{recursive:true,force:true})}
