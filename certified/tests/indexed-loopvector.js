'use strict';
// New indexed and multi-stream vector loops, signed 64-lane arithmetic and
// length proofs. Every generated binary is compared with exact VM results.
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const path=require('node:path'),cp=require('node:child_process');
const engine=require('../src/engine'),VM=require('../src/vm'),fast=require('../src/fast');
const cases=[
  `def indexed(data: text):
    total = 0
    for i in range(len(data)):
        total += data[i] / 7
    return total`,
  `def enumerated(data: text):
    total = 5
    hi = 0
    for i,x in enumerate(data):
        if i % 3 == 0:
            total += x * (i % 19)
        hi = max(hi, i)
    return total + hi`,
  `def mixed(a: i16[1025], b: u8[1025]):
    require len(a) == len(b)
    total = 0
    low = 32767
    for i in range(len(a)):
        z = a[i] - b[i]
        total += z * z
        low = min(low,z)
    return total - low`,
  `def signed(data: i32[1025]):
    total = 1
    low = 0
    for x in data:
        total += x
        low = min(low,x)
    return total - low`,
  `def unsigned(data: u32[1025]):
    total = 0
    high = 0
    for x in data:
        total += x
        high = max(high,x)
    return total + high`,
  `def wide(data: int[0..1000000000000][1025]):
    total = 10
    for x in data:
        if x % 3 != 0:
            total += x / 7
        else:
            total -= x
    return total`,
  `def fourth(data: text):
    total = 0
    for x in data:
        total += x * x * x * x
    return total`,
  `def indexwide(data: text):
    total = 0
    for i,x in enumerate(data):
        total += (i % 65536) * (i % 65536) + x
    return total`,
  `def multi(a: text,b: text,c: text):
    require len(a) == len(b)
    require len(a) == len(c)
    total = 11
    for i,x in enumerate(a):
        z = min(x + b[i], c[i] + i % 7)
        if z % 7 == 1:
            total -= z
        else:
            total += z * z
    return total`
];
const marker='// Raptor AVX2 loop vectorizer';
const codes=[],rows=[],switches=[],fns=[];
let seed=43241;
function random(lo,hi) {
  seed=(Math.imul(1664525,seed)+1013904223)>>>0;
  return Number(lo+(BigInt(seed)* (hi-lo+1n)>>32n));
}
for(const [index,source] of cases.entries()){
  const fn=engine.compile(source),name='raptor_ix'+index;
  const code=fast(fn,name);
  assert.ok(code.includes(marker),source+'\n'+code);
  fns.push(fn);
  codes.push(code);
  const cells=fn[0].params.map(p=>fast.cell(p));
  const inputs=cells.map((c,i)=>'auto a'+i+'=readArray<'+c.type+'>(n);');
  const args=cells.flatMap((c,i)=>['n ? a'+i+'.get()+1 : nullptr','n']);
  switches.push('case '+index+': { '+inputs.join(' ')+' ok = '+name+'_try('+args.join(', ')+', &out); break; }');
  for(const n of [...Array.from({length:40},(_,i)=>i),63,64,65,127,128,129,255,256,257,1023,1024,1025]) {
    for(let pattern=0;pattern<4;pattern++){
      const arrays=cells.map(({lo,hi},i)=>Array.from({length:n},(_,j)=>
        Number(pattern===0?lo:pattern===1?hi:pattern===2?((j+i)%2?lo:hi):random(lo,hi))));
      const ans=VM.execute(fn,arrays);
      assert.ok(ans.ok,ans.message);
      rows.push([index,n,ans.value,...arrays.flat()].join(' '));
    }
  }
}
assert.ok(codes.some(code=>code.includes('4 lanes of signed 64-bit arithmetic')));
assert.ok(codes.some(code=>code.includes('8 lanes of signed 32-bit arithmetic')));
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-indexed-'));
try{
  const cpp=path.join(tmp,'native.cpp'),exe=path.join(tmp,'native');
  fs.writeFileSync(cpp,codes.join('\n')+String.raw`
#include <iostream>
template<typename T> std::unique_ptr<T[]> readArray(int n) {
    // The vector load must not cross the allocation boundary.
    std::unique_ptr<T[]> a(new T[n+1]);
    for(int j=0;j<n;++j){
        int64_t x;
        if(!(std::cin>>x)||int64_t(T(x))!=x)std::abort();
        a[j+1]=T(x);
    }
    return a;
}
int main(){
    int which,n;
    int64_t want;
    while(std::cin>>which>>n>>want){
        int64_t out=-1;
        bool ok=false;
        switch(which){
`+switches.join('\n')+String.raw`
        default: return 3;
        }
        if(!ok||out!=want) {
            std::cerr<<which<<" n="<<n<<" want="<<want<<" got="<<out<<'\n';
            return 4;
        }
    }
    // Shorter secondary data: refuse without touching the output.
    uint8_t b[8]={};
    int16_t a[8]={};
    int64_t out=12345;
    if (raptor_ix2_try(a,8,b,7,&out)||out!=12345) return 5;
    if (raptor_ix8_try(b,8,b,8,b,7,&out)||out!=12345) return 6;
    if (raptor_ix3_try(nullptr,1026,&out)||out!=12345) return 7;
    if (raptor_ix0_try(nullptr,-1,&out)||out!=12345) return 8;
}
`);
  for(const flags of [[],['-DRAPTOR_NO_AVX2']]){
    const sanitize=process.env.SANITIZE?['-fsanitize=address,undefined','-fno-sanitize-recover=all','-no-pie']:[];
    cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-Wall','-Wextra','-Werror',...flags,...sanitize,cpp,'-o',exe],{stdio:'inherit'});
    cp.execFileSync(exe,[],{input:rows.join('\n')+'\n',stdio:['pipe','inherit','inherit']});
  }
  console.log('PASS',cases.length,'indexed, multi-stream and 32/64-bit array kernels;',rows.length,'exact VM cases each with AVX2 and scalar fallback; shorter and overlong streams rejected.');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
