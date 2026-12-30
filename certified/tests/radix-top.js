'use strict';
// Exhaust all admitted input values for four radix reductions whose
// domain contains S² through S²+S-1 (upper chunk may equal S).
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const path=require('node:path'),cp=require('node:child_process');
const E=require('../src/engine'),V=require('../src/vm'),fast=require('../src/fast');
const cases=[
  [`def energy(a: int[0..1000999]):
    x=a
    s=0
    while x > 0:
        d=x%10
        s+=d*d
        x=x/10
    return s`, 1000999,'int64_t d=x%10; want+=d*d;',0],
  [`def peak(a: int[0..1000999]):
    x=a
    s=0
    while x > 0:
        d=x%10
        if d > s:
            s=d
        x=x/10
    return s`,1000999,'want=std::max(want,x%10);',0],
  [`def product(a: int[0..1000999]):
    x=a
    s=1
    while x > 0:
        s=s*(x%10)
        x=x/10
    return s`,1000999,'want*=x%10;',1],
  [`def toggle(a: int[0..10099]):
    x=a
    s=0
    flip=0
    while x > 0:
        d=x%10
        if flip == 1:
            d=d*2
            if d>9:
                d-=9
        s+=d
        flip=1-flip
        x=x/10
    return s`,10099,'int64_t d=x%10; if(flip){d*=2;if(d>9)d-=9;}want+=d;flip^=1;',0]
];
const code=['#include <cassert>','#include <stdint.h>'],body=['int main(){ int64_t out;'];
let total=0;
for(const [i,[source,hi,oracle,init]] of cases.entries()){
  const fn=E.compile(source),name='raptor_test'+i;
  const native=fast(fn,name);
  assert.ok(native.includes('radixHigh'),native);
  code.push(native);
  const call=name+'_try';
  for(const x of [0,1,9,10,99,100,999,1000,hi-99,hi-1,hi]){
    const v=V.execute(fn,[x]);assert.ok(v.ok,v.message);
    body.push('assert('+call+'('+x+',&out)&&out=='+v.value+');');
  }
  body.push('for(int64_t n=0;n<='+hi+';++n){int64_t want='+init+'; [[maybe_unused]] int flip=0; for(int64_t x=n;x;x/=10){'+oracle+'} assert('+call+'(n,&out)&&out==want); } out=-7; assert(!'+call+'('+ (hi+1) +',&out)&&out==-7);');
  total+=hi+1;
}
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'radix-top-'));
try{
  const exe=path.join(tmp,'native');
  cp.execFileSync(process.env.CXX||'g++',['-x','c++','-std=c++17','-O3','-Wall','-Wextra','-Werror','-fsanitize=undefined','-fno-sanitize-recover=all','-','-o',exe],{input:[...code,...body,'}'].join('\n')});
  cp.execFileSync(exe);
  console.log('PASS',total,'exhaustive radix values, 44 VM checks and invalid-domain guards (UBSan).');
} finally{fs.rmSync(tmp,{recursive:true,force:true})}
