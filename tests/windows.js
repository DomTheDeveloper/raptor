'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const cp=require('node:child_process'),R=require('../certified/src/engine');
const fast=require('../certified/src/fast'),windows=require('../certified/src/windows');
const tmp=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'raptor-windows-'));
const source=(vars,body)=>'halt def observer(buf: text) -> int:\n'+
  vars.map(s=>'    var '+s+'\n').join('')+'    var total = 0\n    for c in buf:\n'+
  body.map(s=>'        '+s+'\n').join('')+'    return total\n';
const pair=source(['last: int[0..256] = 256'],['if c < last:','    total += 1','last = c']);
const triple=source(['a = 7','b = 9'],['if a == 7 and b == 9 and c == 11:',
  '    total += 1','a = b','b = c']);
const run=source(['on: int[0..1] = 1'],['if c >= 15 and c < 201:','    if on == 0:',
  '        total += 1','    on = 1','else:','    on = 0']);
const squares=source([],['total += c * c']);
const cases=[
  [pair,'int last=256;','s+=c<last;last=c;'],
  [triple,'int a=7,b=9;','s+=(a==7 && b==9 && c==11);a=b;b=c;'],
  [triple.replace('a == 7 and b == 9 and c == 11','a == c or b >= 121'),
    'int a=7,b=9;','s+=(a==c || b>=121);a=b;b=c;'],
  [run,'bool on=true;','bool now=c>=15 && c<201;s+=now&&!on;on=now;'],
  [squares,'','s+=c*c;'],
  [source(['a = 19','b = 41'],['total += (a + b - c) / 5','a = b','b = c']),
    'int a=19,b=41;','s+=(a+b-c)/5;a=b;b=c;'],
  [source(['a = 256'],['if a < 256:','    if c > a:','        total += c - a',
    '    else:','        total += a - c','a = c']),
    'int a=256;','if(a<256)s+=c>a?c-a:a-c;a=c;'],
  [source([],['total += 65535']),'','s+=65535;'],
  [source(['a = 0','b = 0'],['total += (a + b + c) / 3','a = b','b = c']),
    'int a=0,b=0;','s+=(a+b+c)/3;a=b;b=c;'],
  [source(['a = 255'],['total += (5 * a + c) / 2','a = c']),
    'int a=255;','s+=(5*a+c)/2;a=c;'],
  [source(['a = 0'],['total += a * c / 255','a = c']),
    'int a=0;','s+=a*c/255;a=c;']
];
let program='#include <cassert>\n#include <vector>\n',checks='';
for(const [i,[src,init,step]] of cases.entries()){
  const functions=R.compile(src),name='raptor_test'+i,block=fast(functions,name);
  assert(block.includes('int64_t wi'),src);
  assert.equal(block.includes('Wide16 subtotal'),i>=8,src);
  assert(fast(functions,name,true).includes('int64_t wi'),src);
  program+=block;
  checks+='    { '+init+' int64_t s=0,actual=-1;\n'+
    '      for(int j=0;j<n;j++){ int c=p[j]; '+step+' }\n'+
    '      assert('+name+'_try(p,n,&actual) && actual==s); }\n';
}
const misses=[
  pair.replace('last = c','last = last'),
  triple.replace('a = b\n        b = c','b = c\n        a = b'),
  triple.replace('a == 7','total == 7'),
  triple.replace('a == 7','a % 7 == 0'),
  run.replace('on = 0','on = 1'),
  run.replace('c >= 15','on >= 1'),
  squares.replace('c * c','c * c * c'),
  squares.replace('total = 0','total = 1')
];
for(const src of misses){
  const fn=R.compile(src)[0];
  assert.equal(windows(fn,new Map([['buf',{id:'p',type:'uint8_t',size:{id:'n'}}]]),
    ()=>assert.fail('partial output on a near miss')),false,src);
}
program+='void check(const uint8_t* p,int n){\n'+checks+'}\n'+`
int main(){
    int64_t answer=12345;
    assert(!raptor_test4_try(nullptr,INT64_MAX,&answer) && answer==12345);
    assert(!raptor_test0_try(nullptr,-1,&answer) && answer==12345);
    check(nullptr,0);
    std::vector<uint8_t> v(131074);
    unsigned state=123;
    for(int pattern=0;pattern<5;++pattern){
        const uint8_t triplet[]={7,9,11};
        for(unsigned i=0;i<v.size();++i){
            state=state*1664525u+1013904223u;
            v[i]=pattern==0?0:pattern==1?255:pattern==2?triplet[i%3]:pattern==3?i:state>>24;
        }
        for(int off=0;off<2;++off){
            const uint8_t* p=v.data()+off;
            for(int n=0;n<=160;++n)check(p,n);
            for(int n : {511,512,513,4112,4113,4114,4115,4116,4129,4130,4131,32767,32768,32769,65536,65539,131073})check(p,n);
        }
    }
}`;
try{
  const bin=path.join(tmp,'check');
  for(const flags of [[],['-march=native']]){
    cp.execFileSync('g++',['-x','c++','-std=c++17','-O2',...flags,
      '-fsanitize=undefined','-fno-sanitize-recover=all','-o',bin,'-'],{input:program});
    cp.execFileSync(bin);
  }
  console.log(cases.length+' window reductions matched scalar references in two builds, '+
    misses.length+' near misses were refused');
}finally{fs.rmSync(tmp,{recursive:true,force:true});}
