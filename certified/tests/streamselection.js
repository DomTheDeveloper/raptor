'use strict';

// Compile fresh, renamed kernels. Exact-size allocations put the final load
// against the sanitizer red zone. Compare native and disabled vector paths
// with scalar recurrences including the initial history and final open runs.
const assert=require('node:assert/strict'),cp=require('node:child_process');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const engine=require('../src/engine'),fast=require('../src/fast');

const source=(decls,body,ret='s')=>'halt def sample(buf: text) -> int:\n'+
  decls.map(d=>'    var '+d+'\n').join('')+'    for b in buf:\n'+
  body.map(s=>'        '+s+'\n').join('')+'    return '+ret+'\n';
const distance=source(['old = 511','s = 0'],['if old < 256:','    if old <= b:',
  '        s += b - old','    else:','        s += old - b','old = b']);
const delimiter=source(['n = 0','s = 0'],['if b != 41:','    n += 1','    if n > s:',
  '        s = n','else:','    n = 0']);
const decimal=source(['s = 0','v = 0'],['if b >= 48 and b <= 57:',
  '    v = (v * 10 + b - 48) % 10000','else:','    s += v','    v = 0'],'s + v');
const kernels=[
  [distance,'auto differences','int old=511;','if(old<256)s+=std::abs(old-b); old=b;'],
  [distance.replace('511','19'),'auto differences','int old=19;','s+=std::abs(old-b); old=b;'],
  [delimiter,'auto delimiters','int run=0;','run=b==41?0:run+1; if(run>s)s=run;'],
  [decimal,'auto digitBits','int v=0;','if(b>=48&&b<=57)v=(10*v+b-48)%10000; else{s+=v; v=0;}','s+=v;'],
  [source(['s = 0'],['s += b * b']),'partial[8]','','s+=b*b;'],
  [source(['s = 0','q = 1'],['s += q * b','q += 1']),'partial[8]','','s+=(i+1)*b;'],
  [source(['p = 3','q = 29','s = 0'],['s += (p + q + b) / 3','p = q','q = b']),
    'auto windowBlock','int p=3,q=29;','s+=(p+q+b)/3; p=q; q=b;'],
  [source(['p = 1','s = 0'],['if b > p:','    s += 1','p = b']),
    'auto matchBlock','int p=1;','s+=b>p; p=b;']
];
const misses=[
  [distance.replace('< 256','< 255'),'auto differences'],
  [distance.replace('s += b - old','s += old - b'),'auto differences'],
  [distance.replace('old <= b','old >= b'),'auto differences'],
  [distance.replace('old < 256','b < 256'),'auto differences'],
  [decimal.replace('10000','9999'),'auto digitBits'],
  [delimiter.replace('!=','>'),'auto delimiters']
];
for(const [src,marker] of misses)
  assert(!fast(engine.compile(src),'raptor_miss').includes(marker),src);
let program='#include <cassert>\n#include <cstdlib>\n',checks='';
for(const [k,[src,marker,init,step,done='']] of kernels.entries()){
  const name='raptor_stream'+k,code=fast(engine.compile(src),name);
  assert(code.includes(marker),src);
  program+=code;
  checks+=`{
        int64_t s=0, out=-1;
        ${init}
        for (int i=0;i<n;++i) { int b=data[i]; ${step} }
        ${done}
        assert(${name}_try(data,n,&out) && out==s);
        assert(!${name}_try(nullptr,-1,&out) && out==s);
    }\n`;
}
program+=`
void check(const uint8_t *data,int n) {
    ${checks}
}
int main() {
    check(nullptr,0);
    unsigned state=9;
    auto exercise = [&](int n) {
        int off=n%32;
        auto storage=std::make_unique<uint8_t[]>(n+off);
        auto data=storage.get()+off;
        for(int mode=0;mode<8;++mode){
            for(int i=0;i<n;++i){
                state=1664525*state+1013904223;
                data[i]=mode==0 ? 255 : mode==1 ? 41 :
                        mode==2 ? (i%2 ? 0 : 255) :
                        mode==3 ? (i%64==0||i%64==63 ? 41 : 57) :
                        mode==4 ? (i%137==20||i%137==19 ? 41 : 50) :
                        mode==5 ? (i%2&&i+99<n ? 42 : 57) :
                        mode==6 ? (state%4 ? 41 : 55) : state>>24;
            }
            check(data,n);
        }
    };
    for(int n=1;n<=320;++n) exercise(n);
    for(int n : {512,1024,4096,8192,32768,65536})
        for(int d : {-1,0,1,2,3,15,16,17,31,32,33,63,64,65,127})
            exercise(n+d);
}`;
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-streams-'));
try{
  const exe=path.join(tmp,'check');
  const sanitizer=process.env.ASAN?'address,undefined':'undefined';
  for(const flags of [['-DRAPTOR_NO_AVX2'],['-DRAPTOR_NO_AVX512'],[]]){
    cp.execFileSync(process.env.CXX||'g++',['-x','c++','-std=c++17','-O2','-march=native',
      '-fsanitize='+sanitizer,'-fno-sanitize-recover=all',...flags,'-','-o',exe],{input:program});
    cp.execFileSync(exe);
  }
  console.log(kernels.length+' stream kernels passed scalar and native builds, '+misses.length+' near misses declined');
}finally{fs.rmSync(tmp,{recursive:true,force:true});}
