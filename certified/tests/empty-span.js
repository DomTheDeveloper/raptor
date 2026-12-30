'use strict';
process.env.RAPTOR_EXPERIMENTAL_FOLDS=process.argv.includes('--default')?'':'span';
// A checked empty interval must not bypass the other input's contract.
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const path=require('node:path'),cp=require('node:child_process');
const E=require('../src/engine'),VM=require('../src/vm'),fast=require('../src/fast');
const source=(m,lo,hi,lo2,hi2)=>`def measure(p: int[${lo}..${hi}], q: int[${lo2}..${hi2}]):
    a=p%${m}
    b=q%${m}
    l=a
    r=a+p/${m}
    if b>l:
        l=b
    if b+q/${m}<r:
        r=b+q/${m}
    if r>l:
        return r-l
    return 0`;
const code=['#include <cassert>','#include <stdint.h>'],checks=['int main(){int64_t out;'];
const domains=[[2,0,255,0,255],[3,1,256,6,400],[17,7,65535,0,255],[1000,1,1000000,1,1000000],
               // For 1000, the reciprocal error is 704. Test the last
               // admissible input bound and its immediate successor.
               [1000,0,6100805,0,6100805],[1000,0,6100805,0,6100806],
               [32768,0,1073741823,0,1073741823],[32768,0,1073741824,0,255],
               [46341,12,2147483647,1,4294967295],[4294967295,0,4294967295,0,4294967295]];
let vm=0,oracle=0,rejected=0;
const marker='std::max(start0,start1)';
for(const [i,domain] of domains.entries()){
  const [m,lo,hi,lo2,hi2]=domain,name='raptor_span'+i,call=name+'_try';
  const program=E.compile(source(...domain)),native=fast(program,name);
  assert.ok(native.includes(marker),native);
  const scale=1n<<32n,radix=BigInt(m),cap=BigInt(Math.max(hi,hi2));
  const lanes=radix<=32768n&&cap/radix<=32767n&&cap*(((scale+radix-1n)/radix)*radix-scale)<scale;
  assert.equal(native.includes('__builtin_ia32_pmuludq128'),lanes);
  code.push(native);
  const edges=(l,h)=>Array.from(new Set([l,l+1,m-1,m,m+1,h-1,h].filter(x=>x>=l&&x<=h)));
  for(const a of edges(lo,hi))for(const b of edges(lo2,hi2)){
    const result=VM.execute(program,[a,b]);assert.ok(result.ok,result.message);
    checks.push(`assert(${call}(${a},${b},&out)&&out==${result.value});`);vm++;
  }
  checks.push(`{
    auto verify=[](int64_t a,int64_t b){
      int64_t out=-1, x=a%${m}, y=b%${m};
      int64_t lo=std::max(x,y), hi=std::min(x+a/${m},y+b/${m});
      assert(${call}(a,b,&out)&&out==std::max<int64_t>(0,hi-lo));
    };
    for(int64_t a=${lo};a<${lo+256};++a)for(int64_t b=${lo2};b<${lo2+256};++b)verify(a,b);
    uint64_t seed=931;
    for(int i=0;i<100000;++i){
      seed=seed*6364136223846793005ULL+1;
      int64_t a=${lo}+seed%${hi-lo+1}ULL;
      seed=seed*6364136223846793005ULL+1;
      int64_t b=${lo2}+seed%${hi2-lo2+1}ULL;
      verify(a,b);
    }
  }`);oracle+=65536+100000;
  for(const a of ['INT64_MIN',lo-1,hi+1,'INT64_MAX'])for(const b of [lo2,hi2]){
    checks.push(`out=-7;assert(!${call}(${a},${b},&out)&&out==-7);`);rejected++;
  }
  for(const a of [lo,m-1,m,hi])for(const b of ['INT64_MIN',lo2-1,hi2+1,'INT64_MAX']){
    checks.push(`out=-7;assert(!${call}(${a},${b},&out)&&out==-7);`);rejected++;
  }
  for(const a of [lo,m]){
    checks.push(`assert(!${call}(${a},${lo2},nullptr));`);rejected++;
  }
}
const sample=source(...domains[3]);
for(const variant of [sample.replace('return 0','return 1'),sample.replace('r=b+q/','r=b+p/'),
     sample.replace('r-l','r+l'),sample.replace('a+p/','a+q/'),sample.replace('b=q%1000','b=q%999'),
     source(3,3,1000,0,500),source(3,1,4294967296,0,255)]){
  assert.ok(!fast(E.compile(variant)).includes(marker));
}
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'empty-span-'));
try{
  const exe=path.join(tmp,'native');
  cp.execFileSync(process.env.CXX||'g++',['-x','c++','-std=c++17','-O3','-march=native','-Wall','-Wextra','-Werror',
      '-fsanitize=undefined','-fno-sanitize-recover=all','-','-o',exe],{input:[...code,...checks,'}'].join('\n')});
  cp.execFileSync(exe);
  console.log('PASS',oracle,'native oracle cases,',vm,'VM endpoints,',rejected,'guard failures over',domains.length,'domains (UBSan).');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
