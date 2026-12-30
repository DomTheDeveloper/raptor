'use strict';
const assert=require('node:assert/strict'),cp=require('node:child_process');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const R=require('../certified/src/engine'),fast=require('../certified/src/fast');
const maxruns=require('../certified/src/maxruns');
const above=`halt def observe(buf: text) -> int:
    var count = 0
    var top = 0
    for ch in buf:
        if ch > 117:
            count += 1
            if count > top:
                top = count
        else:
            count = 0
    return top
`;
const between=`halt def observe(buf: text) -> int:
    var top = 0
    var count = 0
    for ch in buf:
        if 199 == ch:
            count = 0
        else:
            count += 1
            if top < count:
                top = count
    return top
`;
const adjacent=`halt def observe(buf: text) -> int:
    var before: int[0..256] = 256
    var count = 0
    var top = 0
    for ch in buf:
        if before == ch:
            count += 1
        else:
            count = 1
        if count > top:
            top = count
        before = ch
    return top
`;
const cases=[
  [above,'c>117',0],
  [above.replace('ch > 117','ch <= 231'),'c<=231',0],
  [between,'c!=199',0],
  [between.replace('199 == ch','129 >= ch'),'c>129',0],
  [adjacent,'prev==c',1],
  [adjacent.replace(': int[0..256] = 256',' = 7').replace('before == ch','ch >= before'),'c>=prev',1]
];
let program='#include <cassert>\n',checks='';
for(const [i,[src,cond,reset]] of cases.entries()){
  const functions=R.compile(src),name='raptor_run'+i;
  for(const cli of [true,false]){
    const code=fast(functions,name,cli);
    assert(code.includes('runTail'),src);
    if(!cli)program+=code;
  }
  checks+=`    {
        int64_t len=0,best=0,actual=-1;
        int prev=256;
        for(int j=0;j<n;++j){
            int c=p[j];
            len=(${cond})?len+1:${reset};
            if(len>best) best=len;
            prev=c;
        }
        assert(${name}_try(p,n,&actual) && actual==best);
    }\n`;
}
const misses=[
  above.replace('count += 1','count += 2'),
  above.replace('count > top','count < top'),
  above.replace('top = count','top = ch'),
  above.replace('return top','return count'),
  above.replace('count = 0','count = 1'),
  above.replace('ch > 117','ch > count'),
  between.replace('count = 0\n        else','count = 1\n        else'),
  between.replace('199 == ch','256 == ch'),
  adjacent.replace('before = ch','before = 3'),
  adjacent.replace('count = 1','count = 0'),
  adjacent.replace('before == ch','before == count')
];
const env=new Map([['buf',{id:'p',size:{id:'n'},type:'uint8_t'}]]);
function reject(fn){
  assert.equal(maxruns(fn,env,()=>assert.fail('partial code emitted'),fast.lit),false);
}
for(const src of misses)reject(R.compile(src)[0]);
const checked=R.compile(adjacent)[0];
checked.body.at(-2).body[2].fit[0].check=true;
reject(checked);
program+='void check(const uint8_t *p,int n){\n'+checks+'}\n'+`
int main(){
    int64_t out=17;
    assert(!raptor_run0_try(nullptr,INT64_MIN,&out) && out==17);
    check(nullptr,0);
    std::vector<uint8_t> bytes(131076);
    unsigned state=71;
    for(int pattern=0;pattern<8;++pattern){
        for(unsigned i=0;i<bytes.size();++i){
            state=1664525u*state+1013904223u;
            bytes[i]=pattern==0?0:pattern==1?255:pattern==2?199:
                pattern==3?i:pattern==4?(i%31?201:0):pattern==5?(i%113?199:200):
                pattern==6?((i+8)/67)%2*255:state>>24;
        }
        for(int off=0;off<=3;++off){
            auto p=bytes.data()+off;
            for(int n=0;n<=166;++n)check(p,n);
            for(int n:{255,256,257,4095,4096,4097,131073})check(p,n);
        }
    }
}`;
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-maxruns-'));
try{
  const bin=path.join(tmp,'check');
  for(const flags of [['-U__AVX2__'],['-march=native']]){
    cp.execFileSync('g++',['-x','c++','-std=c++17','-O2',...flags,
      '-fsanitize=undefined','-fno-sanitize-recover=all','-o',bin,'-'],{input:program});
    cp.execFileSync(bin);
  }
  console.log(cases.length+' longest-run reductions matched scalar references in two builds');
}finally{fs.rmSync(tmp,{recursive:true,force:true});}
