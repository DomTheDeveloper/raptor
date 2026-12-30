'use strict';
// node certified/tests/callback-simd.js --native
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const os=require('node:os'),cp=require('node:child_process');
const R=require('../src/engine'),fast=require('../src/fast');
const sig='def total(xs: Buffer(Int(-100,100), 1024)):\n    ';
const simple='pure def square(x):\n    return x*x\npure def positive(x):\n    return x>0\n';
const examples=[
 simple+sig+'return sum(map(square,filter(positive,xs)))',
 sig+'return sum(map(lambda x: x*x, filter(lambda x: x>0, xs)))',
 sig+'return sum(x*x for x in xs if x>0)',
 sig+'var s=0\n    for x in xs:\n        if x>0:\n            s+=x*x\n    return s',
 simple+'def twice(x):\n    return x+x\ndef step(x):\n    return square(twice(x))\n'+sig+'return sum(map(step,filter(positive,xs)))',
 sig+'let k = 5\n    let inc = |x| x+k\n    return sum(map(inc,xs))',
 'def neg(x):\n    return x<0\ndef rem(x):\n    return x%3\n'+sig+'return sum(map(rem,filter(neg,xs)))'
];
const code=examples.map((s,i)=>{
 const c=fast(R.compile(s),'raptor_test'+i);
 assert.match(c,/loop vectorizer/,s);
 return c;
});
const body=s=>s.slice(s.indexOf('// Raptor AVX2')).replace(/\bw\d+(n?)\b/g,'w$1');
for(const i of [1,2,3])assert.equal(body(code[0]),body(code[i]));
for(const helper of [
 'def change(x: int{-100..100}):\n    return x + 1',
 'def change(x):\n    require x >= -100\n    return x + 1',
 'def change(x) -> Wrap(Byte):\n    return x + 1',
 'def change(x) -> Clamp(Byte):\n    return x + 1',
 'def change(x):\n    print(x)\n    return x + 1',
 'def change(x):\n    return x*x*x*x*x*x*x*x*x*x*x*x',
 'def change(x):\n    if x <= 0:\n        return 0\n    return change(x-1)+1'
]){
 const s=helper+'\n'+sig+'return sum(map(change,xs))';
 const c=fast(R.compile(s));
 assert.doesNotMatch(c,/loop vectorizer/,s);
}
if(process.argv.includes('--native')){
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-simd-'));
 try{
  const source=code.join('\n')+`
int main() {
    int8_t x[1025];
    for (int i=0;i<1025;i++) x[i]=int(i*197%201)-100;
    const decltype(&raptor_test0_try) kernels[]={${code.map((_,i)=>'raptor_test'+i+'_try')}};
    int64_t sum=0,shift=0,rem=0;
    for (int n=0;n<=1024;n++) {
        if(n){
            int64_t v=x[n];
            if(v>0) sum+=v*v;
            shift+=v+5;
            if(v<0) rem+=v%3;
        }
        int64_t want[]={sum,sum,sum,sum,4*sum,shift,rem};
        for(int i=0;i<7;i++) {
            int64_t out[]={42,-1,73};
            if(!kernels[i](x+1,n,out+1)||out[0]!=42||out[2]!=73||out[1]!=want[i]) return 1;
            for(int bad:{-1,1025}) if(kernels[i](x+1,bad,out+1)||out[1]!=want[i])return 2;
            if(kernels[i](x+1,n,nullptr))return 3;
        }
    }
}`;
  for(const extra of [[],['-DRAPTOR_NO_AVX2'],['-DRAPTOR_VECTOR_BITS=512']]){
   cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-march=native','-fsanitize=undefined',
     '-fsanitize-undefined-trap-on-error',...extra,'-x','c++','-','-o','test'],{cwd:dir,input:source});
   cp.execFileSync(path.join(dir,'test'),[],{cwd:dir});
  }
 }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
console.log('PASS 7 vectorized callback patterns and 7 guarded fallbacks'+(process.argv.includes('--native')?', 21,525 native results and rejection tests':''));
