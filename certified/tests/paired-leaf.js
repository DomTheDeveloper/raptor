'use strict';
const assert=require('assert'), cp=require('child_process'),fs=require('fs'),os=require('os'),path=require('path');
const R=require('../src/engine'), fast=require('../src/fast');
const emit=(head,body,name)=>fast(R.compile('halt def example('+head+') -> int:\n    '+body+'\n'),'raptor_'+name);
const h='a: int[19..7654321], b: int[19..7654321]';
const leaf=emit(h,'return (a + 31) / 32 * 32','rounding');
assert(leaf.includes('offset0')&&leaf.includes('offset1'));
assert(!emit(h.replace('19..','20..'),'return a+b','unequal').includes('offset0'));
assert(!emit(h.replaceAll('19..','-1..'),'return a+b','signedInputs').includes('offset0'));
const sat='var p = b % 65536\n    var q = a % 65536\n    if p + q > 65535:\n        return 65535\n    return p + q';
const add=emit(h,sat,'clamp'), twice=emit(h,sat.replace('a %','b %'),'twice');
for(const f of [add,twice]){
 assert(f.includes('satLimit')&&f.includes('satCarry = __builtin_add_overflow'));
 assert(f.indexOf('if (!out)')>=0&&f.indexOf('if (!out)')<f.indexOf('satLimit'));
}
for(const bad of [sat.replace('> 65535','> 65534'),sat.replace('return p + q','return p + p'),sat.replace('a % 65536','a % 65537')])assert(!emit(h,bad,'decline').includes('satLimit'));
const source=`#include <cstdint>
#include <cassert>
#include <initializer_list>
${leaf}
${add}
${twice}
int main(){
 int64_t z=-10;
 for(auto f:{raptor_rounding_try,raptor_clamp_try,raptor_twice_try}){
   assert(!f(19,19,nullptr));
   const int64_t bad[]={INT64_MIN,-1,0,18,7654322,INT64_MAX,4294967315LL};
   for(auto k:bad)assert(!f(k,19,&z)&&!f(19,k,&z)&&z==-10);
 }
 // Exercise every residue on both sides of the carry boundary.
 for(int64_t x=0;x<65536;++x){
   for(int64_t s=65534;s<=65536;++s){
     const auto y=s-x;
     if(y<0||y>=65536)continue;
     assert(raptor_clamp_try(65536+x,131072+y,&z)&&z==(s>65535?65535:s));
   }
 }
 for(int64_t a=19;a<=7654321;++a){
    const auto b=7654321-a+19, u=a%65536+b%65536, t=2*(b%65536);
    assert(raptor_rounding_try(a,b,&z)&&z==(a+31)/32*32);
    assert(raptor_clamp_try(a,b,&z)&&z==(u>65535?65535:u));
    assert(raptor_twice_try(a,b,&z)&&z==(t>65535?65535:t));
 }
}`;
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'paired-leaf-'));
try{
 for(const cc of [process.env.CXX||'g++'])for(const mode of ['-O0','-O3']){
   const output=path.join(tmp,'verify');
   cp.execFileSync(cc,['-std=c++17',mode,'-x','c++','-','-o',output],{input:source});
   cp.execFileSync(output);console.log(cc,mode,'PASS');
 }
}finally{fs.rmSync(tmp,{force:true,recursive:true})}
