'use strict';
// node certified/tests/columns-mask.js [--native]
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const cp=require('node:child_process'),columns=require('../src/columns');
const max=0xffffffff;
const cases=[
  ...[0,1,3,127,255,4095,65535,0x7fffffff,max].map(m=>[0,m,0,m,m!==max]),
  // These must retain their original bounds. [0,254] admits 253 and
  // 254 individually even though their bitwise OR is 255.
  [0,254,0,254,false],[1,256,1,256,false],[0,255,1,256,false],
  [0,255,0,65535,false],[max-255,max,max-255,max,false],
  // Existing Clang block specialization must still validate unused y.
  [0,255,0,255,true,true]
];
const tests=cases.map(([la,ha,lb,hb,mask,round],i)=>{
  const symbol='raptor_m'+i;
  const source='def f(x: int{'+la+'..'+ha+'}, y: int{'+lb+'..'+hb+'}):\n    return '+
    (round?'((x + 7) / 8) * 8':'x + y')+'\n';
  const unit=columns(source,symbol,i);
  assert.deepEqual(unit.info.intervals,[[la,ha],[lb,hb]]);
  assert.equal(unit.code.includes('bits |= a[i] | b[i]'),mask);
  if(round)assert.match(unit.code,/bits > 255u[\s\S]*store\(n-8\)/);
  return {symbol,source};
});
if(process.argv.includes('--native')){
  const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-column-mask-'));
  const opts={cwd:dir,encoding:'utf8',timeout:90000};
  try{
    cp.execFileSync(process.execPath,[require.resolve('../src/columns')],{...opts,input:JSON.stringify(tests)});
    const calls=cases.map(([la,ha,lb,hb,,round],i)=>
      '    check(raptorcheck_m'+i+', '+[la,ha,lb,hb].map(x=>x+'u').join(', ')+', '+!!round+');');
    fs.writeFileSync(path.join(dir,'check.cpp'),`
#include "columns.h"
#include <algorithm>
#include <cassert>

template<class Fn>
void check(Fn run,uint32_t la,uint32_t ha,uint32_t lb,uint32_t hb,bool round){
    assert(run(nullptr,nullptr,nullptr,0).code==RAPTOR_COLUMN_OK);
    for(size_t n: {1,7,8,31,32,33,63,64,65}){
        alignas(64) uint32_t a[65],b[65];
        alignas(64) int64_t all[67];
        int64_t* out=all+1;
        for(size_t i=0;i<n;i++){
            a[i]=i%3==0?ha:i%3==1?la:ha-(ha!=la);
            b[i]=i%3==0?hb:i%3==1?hb-(hb!=lb):lb;
        }
        std::fill(all,all+67,-1);
        assert(run(a,b,out,n).code==RAPTOR_COLUMN_OK);
        assert(all[0]==-1 && out[n]==-1);
        for(size_t i=0;i<n;i++)
            assert(out[i]==(round?(a[i]+7u)&~7u:int64_t(a[i])+b[i]));
        std::fill(all,all+67,-1);
        for(auto p:{a,b}){
            const auto lo=p==a?la:lb,hi=p==a?ha:hb;
            for(uint32_t v:{lo-1u,hi+1u,UINT32_MAX}){
                if(lo<=v && v<=hi)continue;
                for(size_t row:{size_t(0),n/2,n-1}){
                    const auto old=p[row];
                    p[row]=v;
                    const auto r=run(a,b,out,n);
                    assert(r.code==RAPTOR_COLUMN_RANGE && r.argument==(p==a?1u:2u));
                    assert(r.row==row && r.value==v && r.lower==lo && r.upper==hi);
                    assert(std::all_of(all,all+67,[](int64_t x){return x==-1;}));
                    p[row]=old;
                }
            }
        }
    }
}
int main(){
${calls.join('\n')}
}
`);
    cp.execFileSync(process.env.CXX||'g++',['-O3','-march=native','-std=c++17','columns.cpp','check.cpp','-o','check'],opts);
    cp.execFileSync(path.join(dir,'check'),[],opts);
  }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
console.log('PASS',tests.length,'column validation plans'+(process.argv.includes('--native')?', native output, rejection and diagnostics':''));
