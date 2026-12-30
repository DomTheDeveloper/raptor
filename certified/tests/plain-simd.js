'use strict';
// node certified/tests/plain-simd.js --native
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const cp=require('node:child_process'),os=require('node:os');
const E=require('../src/engine'),R=require('../src/errors'),fast=require('../src/fast'),emit=require('../src/emit');
const total='pure def total(xs: int[]):\n    return ';
const square='sum(x*x for x in xs if x>0)';
const callbacks='pure def square(x):\n    return x*x\npure def positive(x):\n    return x>0\n';
const sources=[
 total+square,
 total.replace(': int[]','')+square,
 total.replace('int[]','int[1024]')+square,
 total+'sum(map(lambda x: x*x, filter(lambda x: x>0, xs)))',
 callbacks+total+'sum(map(square, filter(positive, xs)))',
 total+'xs.iter().filter(|x| x>0).map(|x| x*x).sum()'
];
const code=sources.map((s,i)=>{
 const c=fast(E.compile(s),'raptor_total'+i);
 assert.match(c,/loop vectorizer/,s);
 assert.match(c,/_try\(const int64_t \*w\d+, int64_t w\d+n, int64_t\* out\)/,s);
 return c;
});
const body=c=>c.slice(c.indexOf('// Raptor AVX2')).replace(/\bw\d+(n?)\b/g,'w$1');
for(const i of [1,3,4,5])assert.equal(body(code[0]),body(code[i]));
for(const expr of ['sum(1/x for x in xs if x>0)','sum(x*x*x*x*x*x for x in xs)'])
 assert.doesNotMatch(fast(E.compile(total+expr)),/loop vectorizer/);
const dot=`pure def dot(xs: int[], ys: int[1024]):
    require len(xs) <= len(ys)
    var s=0
    for i in range(len(xs)):
        s+=xs[i]*ys[i]
    return s`;
const other=[dot,total+square+'*3 + 2',total+'sum(x%3 for x in xs if x<0)'].map((s,i)=>{
 const c=fast(E.compile(s),'raptor_other'+i);
 assert.match(c,/loop vectorizer/,s);
 return c;
});
const samples=[
 [],[-2049,-2048,0,2047,2048],Array.from({length:33},(_,i)=>i*127-2048),
 [...Array(16).fill(2047),3000000000],
 ['-9223372036854775808',...Array(15).fill(1)],
 ['9223372036854775807',...Array(16).fill(2)],
 [3000000000,3000000000],['18446744073709551617','-18446744073709551617',1]
];
const expected=xs=>xs.reduce((s,x)=>BigInt(x)>0n?s+BigInt(x)**2n:s,0n);
for(const s of sources)for(const xs of samples)
 assert.deepEqual(R.run(s,[xs]),{ok:true,value:expected(xs)},s);
if(process.argv.includes('--native')){
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-plain-simd-'));
 const exe=path.join(dir,'check');
 const build=(input,flags)=>cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-march=native',
   '-fsanitize=undefined','-fsanitize-undefined-trap-on-error','-x','c++','-',...flags,'-o',exe],{cwd:dir,input});
 try{
  const program=[...code,...other].join('\n')+`
#include <sys/mman.h>
#include <unistd.h>
int main() {
    // End the input at an unreadable page. Vary length and starting
    // alignment, including a pointer into the guard page for length zero.
    const size_t page=sysconf(_SC_PAGESIZE);
    const size_t bytes=(1024*sizeof(int64_t)+page-1)/page*page;
    void *mem=mmap(nullptr,bytes+page,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if(mem==MAP_FAILED)return 1;
    auto end=reinterpret_cast<int64_t *>(static_cast<char *>(mem)+bytes);
    if(mprotect(end,page,PROT_NONE))return 2;
    const decltype(&raptor_total0_try) kernels[]={${code.map((_,i)=>'raptor_total'+i+'_try')}};
    int64_t sum=0;
    for(int n=0;n<=1024;n++){
        auto x=end-n;
        if(n){
            const int64_t v=*x=(n*197%4096)-2048;
            if(v>0)sum+=v*v;
        }
        for(auto fn:kernels){
            int64_t out[]={42,-1,73};
            if(!fn(x,n,out+1)||out[0]!=42||out[1]!=sum||out[2]!=73)return 3;
            if(fn(x,n,nullptr)||fn(x,-1,out+1)||fn(nullptr,1,out+1)||out[1]!=sum)return 4;
        }
    }
    int64_t out=17;
    if(raptor_total2_try(end,1025,&out)||raptor_total0_try(end,1000001,&out)||out!=17)return 5;
    if(!raptor_total0_try(nullptr,0,&out)||out)return 6;
    // Worst-case lane totals, on both sides of a partial block boundary.
    std::vector<int64_t> v(1000000,2047);
    for(int n:{4087,4088,4089,4096,8175,8176,8177,8192,1000000})
        if(!raptor_total0_try(v.data(),n,&out)||out!=int64_t(n)*2047*2047)return 7;
    int64_t x[33]={},y[33]={};
    for(auto &a:x)a=1;
    for(auto &a:y)a=2;
    for(int i:{0,7,8,15,16,31,32}){
        for(int64_t a:{-100000LL,-2049LL,-2048LL,2047LL,2048LL,3000000000LL}){
            x[i]=a;
            for(auto fn:kernels)
                if(!fn(x,33,&out)||out!=32+(a>0?a*a:0))return 8;
            x[i]=1;y[i]=a;
            if(!raptor_other0_try(x,33,y,33,&out)||out!=64+a)return 9;
            y[i]=2;
        }
        // Results are committed only after all terms and the final expression fit.
        out=17;x[i]=INT64_MAX;
        if(raptor_total0_try(x,33,&out)||out!=17)return 10;
        x[i]=2000000000;
        if(raptor_other1_try(x,33,&out)||out!=17)return 11;
        x[i]=INT64_MIN;
        if(!raptor_other2_try(x,33,&out)||out!=INT64_MIN%3)return 12;
        x[i]=1;
    }
    out=17;
    if(raptor_other0_try(x,33,y,32,&out)||raptor_other0_try(x,33,y,1025,&out)||
       raptor_other0_try(x,33,nullptr,33,&out)||out!=17)return 13;
    x[0]=x[1]=3000000000LL;
    if(raptor_total0_try(x,33,&out)||out!=17)return 14;
    munmap(mem,bytes+page);
}`;
  for(const flags of [[],['-DRAPTOR_NO_AVX2'],['-DRAPTOR_VECTOR_BITS=512']]){
   build(program,flags);
   cp.execFileSync(exe,[],{cwd:dir});
  }
  const native=emit(sources[4]);
  assert.ok(native.ok&&native.fast,native.message);
  assert.match(native.code,/loop vectorizer/);
  build(native.code,['-lgmpxx','-lgmp']);
  for(const xs of samples)
   assert.equal(cp.execFileSync(exe,['['+xs.join(',')+']'],{encoding:'utf8'}),expected(xs)+'\n');
 }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
console.log('PASS plain integer SIMD, named callbacks, inferred and capped arrays'+
 (process.argv.includes('--native')?', native bounds, checked tails and GMP retry':''));
