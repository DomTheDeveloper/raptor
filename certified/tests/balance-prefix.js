'use strict';
process.env.RAPTOR_EXPERIMENTAL_FOLDS='blocks';
// Test the exact compiler-selected neutral-prefix and general balance paths.
const assert=require('node:assert/strict'),cp=require('node:child_process');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const engine=require('../src/engine'),fast=require('../src/fast');
const source=(a,b)=>`halt def sample(buf: text) -> int:
    var depth = 0
    var bad = 0
    for x in buf:
        if x == ${a}:
            depth += 1
        if x == ${b}:
            if depth > 0:
                depth -= 1
            else:
                bad = 1
    if depth == 0 and bad == 0:
        return 1
    return 0
`;
const pairs=[[40,41],[0,255],[255,0],[127,191],[41,40],[129,204]];
let program='#include <cassert>\n#include <cstdio>\n#include <memory>\n#include <stdint.h>\n',checks='';
for(const [i,[a,b]] of pairs.entries()){
  const code=fast(engine.compile(source(a,b)),'raptor_balance'+i);
  assert(code.includes('cursor<=streamN-128'));
  assert(code.includes('cursor<=streamN-256'));
  program+=code;
  checks+=`
    {
        int64_t depth=0,out=-999;
        bool valid=true;
        for(int j=0;j<n;++j) {
            depth+=(data[j]==${a})-(data[j]==${b});
            if(depth<0) valid=false;
        }
        const int64_t want=valid && depth==0;
        assert(raptor_balance${i}_try(data,n,&out) && out==want);
        assert(!raptor_balance${i}_try(nullptr,-1,&out) && out==want);
        assert(!raptor_balance${i}_try(nullptr,INT64_MAX,&out) && out==want);
        assert(!raptor_balance${i}_try(data,n,nullptr));
    }\n`;
}
assert(!fast(engine.compile(source(41,41)),'raptor_same').includes('cursor<=streamN-128'));
program+=`
uint64_t count=0;
void check(const uint8_t* data,int n) {
    ${checks}
    count+=${pairs.length};
}
int main() {
    check(nullptr,0);
    const uint8_t pair[][2]={{40,41},{0,255},{255,0},{127,191},{41,40},{129,204}};
    uint32_t rng=2937;
    auto exercise = [&](int n) {
        int off=n%57;
        auto storage=std::make_unique<uint8_t[]>(n+off);
        auto data=storage.get()+off;
        for (auto &p:pair) {
            uint8_t a=p[0],b=p[1],neutral=1;
            while(neutral==a||neutral==b) ++neutral;
            // All-neutral and every possible location of first event, before,
            // at, or beyond both vector and paired-vector boundaries.
            std::fill_n(data,n,neutral);
            check(data,n);
            for(int j=0;j<n;++j) {
                data[j]=b;check(data,n);data[j]=a;check(data,n);
                if(j+1<n) { data[j+1]=b;check(data,n);data[j+1]=neutral; }
                data[j]=neutral;
            }
            for(int mode=0;mode<9;++mode) {
                int prefix=mode*31;
                for(int i=0;i<n;++i) {
                    rng=1664525*rng+1013904223;
                    data[i]=mode==0 ? b : mode==1 ? a :
                        mode==2 ? (i%2?a:b) : mode==3 ? (i%2?b:a) :
                        mode==4 ? (i<128?neutral:(i%2?b:a)) :
                        mode==5 ? (i<128?neutral:(i%2?a:b)) :
                        mode==6 ? (i<prefix?neutral:(rng>>24)) :
                        mode==7 ? (i<prefix?neutral:(rng%4?a:b)) :
                        (i<prefix?neutral:(rng%4?b:a));
                }
                check(data,n);
            }
        }
    };
    for(int n=1;n<=192;++n) exercise(n);
    for(int n : {193,254,255,256,257,319,320,321,383,384,385,511,512,513,1023,1024,1025})
        exercise(n);
    // Long neutral prefixes and suffixes without quadratic sweep.
    for(int n : {2048,4095,4096,4097,65535,65536,65537}) {
        auto data=std::make_unique<uint8_t[]>(n);
        for(auto &p:pair) {
            std::fill_n(data.get(),n,1);
            check(data.get(),n);
            for(int j:{0,63,64,127,128,129,n-2,n-1}){
                data[j]=p[1];check(data.get(),n);
                data[j]=p[0];check(data.get(),n);
                if(j+1<n){data[j+1]=p[1];check(data.get(),n);data[j+1]=1;}
                data[j]=1;
            }
        }
    }
    printf("%llu exact checked-oracle cases\\n",(unsigned long long)count);
}
`;
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-balance-prefix-'));
try{
 const exe=path.join(tmp,'check');
 const sanitizer=process.env.ASAN?'address,undefined':'undefined';
 for(const flags of [['-DRAPTOR_NO_AVX2'],['-DRAPTOR_NO_AVX512'],['-DRAPTOR_NO_BMI2'],[]]){
  cp.execFileSync(process.env.CXX||'g++',['-x','c++','-std=c++17','-O2','-march=native',
   '-fsanitize='+sanitizer,'-fno-sanitize-recover=all',...flags,'-','-o',exe],{input:program});
  process.stdout.write(cp.execFileSync(exe));
 }
}finally{fs.rmSync(tmp,{recursive:true,force:true});}
