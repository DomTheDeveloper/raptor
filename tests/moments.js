'use strict';
const assert=require('node:assert/strict');
const R=require('../certified/src/engine'),fast=require('../certified/src/fast');
const emit=require('../certified/src/emit'),lower=require('../certified/src/moments');
const modular=(u,v,m,k)=>`halt def pair(data: text) -> int:
    var u = ${u}
    var v = ${v}
    for byte in data:
        u = (u + byte) % ${m}
        v = (v + u) % ${m}
    return ${k} * v + u
`;
const position=`halt def position_sum(data: text) -> int:
    var s = 0
    var i = 1
    for x in data:
        s += i * x
        i += 1
    return s
`;
const variants=[[0,0,255,256],[1,0,65521,65536],[12,10,13,29],[65535,65535,65536,65536]];
let cpp='#include <cassert>\n',cases='',verified=0;
function expected(p,bytes){
  let [a,b,m,k]=p||[0,0,0,0],s=0;
  for(let i=0;i<bytes.length;i++){
    if(p){a=(a+bytes[i])%m;b=(b+a)%m}
    else s+=(i+1)*bytes[i];
  }
  return p?k*b+a:s;
}
function chunks(p,bytes){
  let [a,b,m,k]=p||[0,0,0,0],s=0;
  for(let off=0;off<bytes.length;off+=4096){
    let u=0,v=0,n=Math.min(4096,bytes.length-off);
    for(let j=0;j<n;j++){
      u+=bytes[off+j];v+=bytes[off+j]*(p?n-j:j+1);
    }
    assert(v+n*a+b<=4294967295);
    if(p){b=(b+n*a+v)%m;a=(a+u)%m}
    else s+=off*u+v;
  }
  return p?k*b+a:s;
}
for(const [i,p] of [...variants,null].entries()){
  const src=p?modular(...p):position,name='raptor_moment'+i;
  const fs=R.compile(src),kernel=fast(fs,name);
  assert(kernel.includes('weighted +=')&&emit(src).code.includes('weighted +='));
  cpp+=kernel;
  for(const n of [0,1,2,15,31,32,33,4095,4096,4097,8191,8192,8193,65537,262144]){
    for(let pattern=0;pattern<3;pattern++){
      const bytes=Uint8Array.from({length:n},(_,j)=>pattern===0?255:pattern===1?0:(j*137+17)%256);
      const want=expected(p,bytes);
      assert.equal(chunks(p,bytes),want);
      cases+='for(int j=0;j<'+n+';++j) bytes[j]='+['255','0','(j*137+17)%256'][pattern]+';\n';
      cases+='assert('+name+'_try(bytes,'+n+',&out)&&out=='+want+'LL);\n';
      verified++;
    }
  }
}
const src=modular(1,0,255,256);
const input=new Map([['data',{id:'p',size:{id:'n'},type:'uint8_t'}]]);
for(const miss of [src.replace('v + u) % 255','v + u) % 256'),src.replace('v + u)','v + byte)'),
                   src.replace('256 * v','256 * u'),position.replace('i += 1','i += 2'),
                   position.replace('i * x','i * i'),modular(1,0,65537,2)]){
  assert.equal(lower(R.compile(miss)[0],input,()=>assert.fail('partial emission')),false);
}
console.log(verified+' block sums matched scalar references and 6 near misses declined');
if(process.argv.includes('--native')){
  const fs=require('node:fs'),cp=require('node:child_process');
  const dir=fs.mkdtempSync(require('node:path').join(require('node:os').tmpdir(),'moments-'));
  try{
    const start='int main(){int64_t out=99; static uint8_t bytes[262144];\n'+
      'assert(!raptor_moment4_try(nullptr,268435456,&out)&&out==99);\n';
    cp.execFileSync('g++',['-std=c++17','-O3','-march=native','-fsanitize=undefined',
      '-fno-sanitize-recover=all','-x','c++','-','-o',dir+'/check'],{input:cpp+start+cases+'}\n'});
    cp.execFileSync(dir+'/check');
  }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
