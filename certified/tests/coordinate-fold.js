'use strict';
// Validate the exact quotient/remainder difference rewrite over multiple
// bases, including i32 endpoint combinations and non-power-of-two radices.
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const path=require('node:path'),cp=require('node:child_process');
const E=require('../src/engine'),VM=require('../src/vm'),fast=require('../src/fast');
const source=(m,limit)=>`def distance(a: int[0..${limit}], b: int[0..${limit}]):
    x=a%${m}
    y=b%${m}
    u=a/${m}
    v=b/${m}
    s=0
    if x>y:
        s=x-y
    else:
        s=y-x
    if u>v:
        return s + (u-v)
    return s + (v-u)`;
const code=['#include <cassert>','#include <stdint.h>'],body=['int main(){int64_t out;'];
let vmCount=0,total=0;
const cases=[[2,1000000],[3,1000000],[32,1000000],[1000,2147483647],[46341,2147483647],[2147483647,2147483647],[1000,4294967295]];
for(const [i,[m,limit]] of cases.entries()){
    const f=E.compile(source(m,limit)),name='raptor_coord'+i,call=name+'_try';
    const native=fast(f,name);
    // Last case has large inputs; preserve the existing coordinate difference path.
    if(i!==cases.length-1)assert.ok(native.includes('highDiff * '+m),native);
    else assert.ok(!native.includes('highDiff * '+m));
    code.push(native);
    const edge=[0,1,m-1,m,m+1,limit-2,limit-1,limit].filter(x=>x>=0&&x<=limit);
    for(const a of edge)for(const b of edge){
      const v=VM.execute(f,[a,b]);assert.ok(v.ok,v.message);
      body.push('assert('+call+'('+a+','+b+',&out)&&out=='+v.value+');');vmCount++;
    }
    body.push(`for(int64_t a=0;a<=255;++a)for(int64_t b=0;b<=255;++b){
      int64_t q=a/${m}-b/${m}, r=a%${m}-b%${m};
      int64_t want=(q<0?-q:q)+(r<0?-r:r);
      assert(${call}(a,b,&out)&&out==want);
    }
    { uint64_t seed=7291;
      for(int i=0;i<100000;++i){
        seed=seed*6364136223846793005ULL+1ULL;
        int64_t a=seed%${limit+1}ULL;
        seed=seed*6364136223846793005ULL+1ULL;
        int64_t b=seed%${limit+1}ULL;
        int64_t q=a/${m}-b/${m}, r=a%${m}-b%${m};
        int64_t want=(q<0?-q:q)+(r<0?-r:r);
        assert(${call}(a,b,&out)&&out==want);
      }
    }
    out=-7;assert(!${call}(-1,0,&out)&&out==-7);
    assert(!${call}(0,INT64_C(${limit+1}),&out)&&out==-7);`);
    total+=65536+100000;
}
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'coordinate-fold-'));
try{
  const exe=path.join(tmp,'native');
  cp.execFileSync(process.env.CXX||'g++',['-x','c++','-std=c++17','-O3','-Wall','-Wextra','-Werror','-fsanitize=undefined','-fno-sanitize-recover=all','-','-o',exe],{input:[...code,...body,'}'].join('\n')});
  cp.execFileSync(exe);
  console.log('PASS',total,'native coordinate checks and',vmCount,'VM endpoint checks across 7 domains (UBSan).');
} finally{fs.rmSync(tmp,{recursive:true,force:true})}
