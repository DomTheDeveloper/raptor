'use strict';
// node certified/tests/column-arithmetic.js --native
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const cp=require('node:child_process');
const root=(product,upper,steps)=>`var lo = 0
    var hi = ${upper}
    var i = ${steps}
    while i > 0:
        var mid = (lo + hi) / 2
        if ${product} <= a:
            lo = mid
        else:
            hi = mid
        i -= 1
    return lo`;
const sat=m=>`var x = a % ${m}
    var y = b % ${m}
    if x + y > ${m-1}:
        return ${m-1}
    return x + y`;
const bodies={
  square:root('mid * mid',1001,10),
  cube:root('mid * mid * mid',101,7),
  digits:`var x = a
    var s = 0
    while x > 0:
        s += x % 10
        x = x / 10
    return s`,
  byte:sat(256),word:sat(65536),round:'return (a + 63) / 64 * 64',
  triangle:`var z = b + a
    return z * (z + 1) / 2 + a`,
  residue:`var z = a % 11
    if z == 10:
        if b % 24 == 0 or (b % 2 == 0 and b % 6 != 0):
            return 42
        return 41
    return 41`
};
const tests=Object.entries(bodies).map(([name,body])=>({
  symbol:'raptor_'+name,source:`halt def f(a: int{1..1000000}, b: int{1..1000000}) -> int:
    ${body}
`
}));
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-arithmetic-'));
const opts={cwd:dir,encoding:'utf8',timeout:90000};
try{
  cp.execFileSync(process.execPath,[require.resolve('../src/columns')],{...opts,input:JSON.stringify(tests)});
  const code=fs.readFileSync(path.join(dir,'columns.cpp'),'utf8');
  assert.match(code,/__AVX512F__[^\n]*\n#include <immintrin.h>\n#endif/);
  assert.match(code,/paddusb256/);
  assert.match(code,/paddusw256/);
  if(process.argv.includes('--native')){
    fs.writeFileSync(path.join(dir,'check.cpp'),`
#include "columns.h"
#include <algorithm>
#include <cassert>
#include <vector>
static bool valid(int k,uint32_t x,uint32_t y,int64_t z){
    if(k==6){int64_t s=int64_t(x)+y;return z==s*(s+1)/2+x;}
    if(k==7)return z==41+(x%11==10 && (y%24==0 || (y%2==0 && y%6!=0)));
    if(z<0 || z>1000000) return false;
    switch(k){
        case 0: return z*z<=x && x<(z+1)*(z+1);
        case 1: return z*z*z<=x && x<(z+1)*(z+1)*(z+1);
        case 2: {int sum=0;for(;x;x/=10)sum+=x%10;return sum==z;}
        case 3: return z==std::min(255u,(x&255)+(y&255));
        case 4: return z==std::min(65535u,(x&65535)+(y&65535));
        default: return z>=x && z-x<64 && z%64==0;
    }
}
int main(){
    const decltype(&raptor_square) run[]={${tests.map(t=>t.symbol).join(',')}};
    for(size_t n:{0,1,7,8,9,15,16,17,31,32,33,63,64,65,1000000}){
        std::vector<uint32_t> a(n+1), b(n+1);
        std::vector<int64_t> cells(n+10);
        for(size_t i=1;i<=n;i++){
            a[i]=i;
            b[i]=1+(i*7919ull)%1000000;
        }
        for(int k=0;k<${tests.length};k++){
            for(int off=1;off<=(n<100?8:1);off++){
                std::fill(cells.begin(),cells.end(),-1);
                auto out=cells.data()+off;
                assert(run[k](a.data()+1,b.data()+1,out,n));
                assert(out[-1]==-1 && out[n]==-1);
                for(size_t i=1;i<=n;i++)assert(valid(k,a[i],b[i],out[i-1]));
                if(!n) continue;
                for(auto p:{a.data(),b.data()}){
                    auto old=p[n];
                    p[n]=1000001;
                    std::fill(cells.begin(),cells.end(),-1);
                    assert(!run[k](a.data()+1,b.data()+1,out,n));
                    assert(std::all_of(cells.begin(),cells.end(),[](auto x){return x==-1;}));
                    p[n]=old;
                }
            }
        }
    }
}
`);
    for(const flags of [[],['-DRAPTOR_NARROW_COLUMNS'],['-fsanitize=undefined','-fsanitize-undefined-trap-on-error']]){
      cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-march=native',...flags,'columns.cpp','check.cpp','-o','check'],opts);
      cp.execFileSync(path.join(dir,'check'),[],opts);
    }
  }
}finally{fs.rmSync(dir,{recursive:true,force:true})}
console.log('PASS 8 column plans'+(process.argv.includes('--native')?', 1,000,000 inputs per kernel, short batches, unaligned stores, rejection, narrow and UBSan builds':''));
