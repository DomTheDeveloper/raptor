'use strict';
// Check 32-bit and 64-bit CLZ/CTZ paths against the source loops.
const fs=require('node:fs'),cp=require('node:child_process'),os=require('node:os'),path=require('node:path');
const emit=require('../src/fast'),R=require('../src/engine');
const sources={
  integer_width:`halt def integer_width(a: int[1..1000000], b: int[1..1000000]) -> int:
    var x = a
    var n = 0
    while x > 0:
        n += 1
        x = x / 2
    return n
`,
  trailing_zeros:`halt def trailing_zeros(a: int[1..1000000], b: int[1..1000000]) -> int:
    var x = a
    var s = 0
    while x > 0:
        if x % 2 == 1:
            return s
        s += 1
        x = x / 2
    return s
`,
  saturating_add:`halt def saturating_add(a: int[1..1000000], b: int[1..1000000]) -> int:
    var x = a % 65536
    var y = b % 65536
    if x + y > 65535:
        return 65535
    return x + y
`,
};
let test='#include <cassert>\n#include <cstdio>\n';
let calls=[];
for (const name of ['integer_width','trailing_zeros','saturating_add']){
 const read=sources[name];
 for (const lo of [0,1])for(const hi of [1000000,4294967295,4294967296,9223372036854775807n]){
   if(name==='saturating_add'&&(lo!==1||hi!==1000000))continue;
   let fn='raptor_'+calls.length;
   test+=emit(R.compile(read.replaceAll('1..1000000',lo+'..'+hi)),fn)+'\n';
   calls.push('  check('+fn+'_try,'+lo+','+hi+'LL,'+(['integer_width','trailing_zeros','saturating_add'].indexOf(name))+');');
 }
}
const input=test+`
int main() {
 unsigned count=0;
 auto check=[&](auto f,int64_t lo,int64_t hi,int op){
   auto run=[&](int64_t a,int64_t b){
    int64_t out=-2;
    bool ok=(lo<=a&&a<=hi&&lo<=b&&b<=hi);
    assert(!f(a,b,nullptr));
    assert(f(a,b,&out)==ok);
    int64_t want=ok?0:-2;
    if(ok){
      if(op==0)for(int64_t v=a;v;v/=2)++want;
      if(op==1)for(int64_t v=a;v&&v%2==0;v/=2)++want;
      if(op==2)want=std::min<int64_t>(a%65536+b%65536,65535);
    }
    assert(out==want);
    ++count;
   };
   for(int64_t i=0;i<=1000000;++i)run(i,1000000-i);
   int64_t edges[]={INT64_MIN,-1,0,1,2,65535,65536,hi-1,hi,hi==INT64_MAX?INT64_MIN:hi+1,INT64_MAX};
   for(auto a:edges)for(auto b:edges)run(a,b);
   for(int i=0;i<=62;++i)for(int j=-1;j<=1;++j){run((INT64_C(1)<<i)+j,lo);run(hi,(INT64_C(1)<<i)+j);}
 };
`+calls.join('\n')+'\n printf("PASS %u comparisons\\n",count);\n}\n';
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'scan-check-'));
try{
  const bin=path.join(tmp,'check');
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O2','-march=native','-fsanitize=undefined',
    '-fsanitize-undefined-trap-on-error','-x','c++','-','-o',bin],{input});
  cp.execFileSync(bin,{stdio:'inherit'});
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
