'use strict';
// Run with node certified/tests/combine.js [path/to/prior/certified].
const A=require('node:assert/strict'),fs=require('node:fs'),cp=require('node:child_process'),
  path=require('node:path'),os=require('node:os'),V=require('../src/vm'),
  E=require('../src/engine'),W=require('../src/width'),fast=require('../src/fast');
const marker='Raptor exact address expression';
const examples=[
`def address(a:u32,b:u32):
    t = a * a + b * b + 2*a*b
    return t-(a+b)*(a+b) + a + 4*b + 17`,
`def address(a:u8,b:u8) -> u32:
    x = a+b
    return x+a*4-b`,
`def address(a:i32,b:i32):
    var t = a*b
    t = t + a*8
    return (t*3-b*a*3)/3+b-12`,
`def address(a:i64,b:i64):
    x = a*a*b*b
    return x-b*a*b*a+a`,
`def address(a:i32,b:i32):
    x = b-a
    return a + x - b + 42`,
`def address(a:i32,b:i32):
    x = a*b
    return x-a*b+a*9-2147483648`
];
const refused=[
 'return a*b+a*4+b',
 'return a*4+b*4+17',
 'return (a*3+b)/2+17',
 'return (a*2+b)%13+17',
 'return a*4+b+2147483648',
 'return a*4+max(b,2)+17',
 'return a*a*a*a*a-a*a*a*a*a+b'
];
function code(text,id){return fast(E.compile(text,{identities:false}),id)}
for(const body of refused){
 const src='def address(a:i32,b:i32):\n    '+body;
 A(!code(src,'raptor_no').includes(marker),body);
}
A(!code(examples[0].replace('a:u32,b:u32','a:i64,b:i64'),'raptor_no').includes(marker));
A(!code(examples[1].replace('x = a+b','x: int[0..510] = a+b'),'raptor_no').includes(marker));
const temp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-combine-'));
const CXX=process.env.CXX||'g++';
const run=(...args)=>cp.execFileSync(CXX,args,{cwd:temp,encoding:'utf8'});
try{
 const cpp=['#include <cassert>'],main=['int main(){'];
 let comparisons=0;
 for(const [i,src] of examples.entries()){
  const id='raptor_combine'+i,kernel=code(src,id),f=E.compile(src,{identities:false});
  A(kernel.includes(marker),src);cpp.push(kernel);
  const values=p=>{
   const [lo,hi]=p.domain;
   return [...new Set([-(1n<<63n),lo,lo+1n,-1n,0n,1n,127n,255n,256n,hi-1n,hi,(1n<<63n)-1n])];
  };
  const [x,y]=f[0].params.map(values);
  main.push('{struct Case {int64_t x,y; bool ok; int64_t answer;}; const Case cases[]={');
  for(const a of x)for(const b of y){
   const v=V.execute(f,[a,b]);comparisons++;
   main.push('{'+[W.literal(a),W.literal(b),v.ok,W.literal(v.ok?v.value:42n)]+'},');
  }
  main.push(`}; for(auto c:cases){ int64_t out=42; assert(${id}_try(c.x,c.y,&out)==c.ok); assert(out==c.answer); }}`);
 }
 main.push(`for(int64_t a=0;a<256;++a)for(int64_t b=0;b<256;++b){
  int64_t out=-1; assert(raptor_combine1_try(a,b,&out)&&out==5*a);
 } }`);
 fs.writeFileSync(path.join(temp,'check.cpp'),[...cpp,...main].join('\n'));
 run('-std=c++17','-O2','-Wall','-Wextra','-Werror','-fsanitize=undefined','-fno-sanitize-recover=all','check.cpp','-o','check');
 cp.execFileSync(path.join(temp,'check'));
 console.log('PASS',comparisons,'VM comparisons, 65536 byte pairs,',refused.length+2,'refusals');
 if(process.arch==='x64'&&process.platform==='linux'){
  const inspect=(tag,kernel)=>{
   const wrapper='extern "C" int64_t address(int64_t a,int64_t b){int64_t out; return raptor_combine0_try(a,b,&out)?out:-1;}';
   fs.writeFileSync(path.join(temp,'probe.cpp'),kernel+'\n'+wrapper);
   run('-std=c++17','-O3','-march=native','-Daddress=probe'+tag,'-c','probe.cpp','-o',tag+'.o');
   const asm=run('-std=c++17','-O3','-march=native','-S','-masm=intel','probe.cpp','-o','-');
   const body=asm.split(/^address:.*$/m)[1].split(/^\s*\.size\s+address/m)[0];
   console.log(tag,body.trim());
   return body;
  };
  if(process.argv[2]){
   const src=path.resolve(process.argv[2],'src');
   inspect('Before',require(src+'/fast')(require(src+'/engine').compile(examples[0],{identities:false}),'raptor_combine0'));
  }
  const asm=inspect('Combined',cpp[1]);
  A.match(asm,/\blea\s+.*(?:\*4|4\*)/);
  A.doesNotMatch(asm,/\b(?:imul|mul|mulx)\b/);
  if(process.argv[2]) {
   const bench=`#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <ctime>
extern "C" int64_t probeBefore(int64_t,int64_t);
extern "C" int64_t probeCombined(int64_t,int64_t);
static uint32_t a[4096], b[4096];
static uint64_t now(){timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t); return 1000000000ULL*t.tv_sec+t.tv_nsec;}
int main(){
 uint32_t z=137;uint64_t expected=0;
 for(int i=0;i<4096;++i){
  a[i]=(z=z*1664525+1013904223)>>2;b[i]=(z=z*1664525+1013904223)>>2;
  expected+=a[i]+4ULL*b[i]+17;
 }
 auto run=[&](int64_t (*f)(int64_t,int64_t)){
  uint64_t start=now(),sum=0;
  for(int j=0;j<64;++j)for(int i=0;i<4096;++i)sum+=f(a[i],b[i]);
  uint64_t elapsed=now()-start;
  if(sum!=64*expected)std::abort();
  return double(elapsed)/(64*4096);
 };
 for(int round=-2;round<21;++round){
  double x,y;
  if(round%2){y=run(probeCombined);x=run(probeBefore);}
  else{x=run(probeBefore);y=run(probeCombined);}
  if(round>=0)printf("%d,%.6f,%.6f,%.6f\\n",round,x,y,x/y);
 }
}`;
   fs.writeFileSync(path.join(temp,'bench.cpp'),bench);
   run('-std=c++17','-O3','-march=native','bench.cpp','Before.o','Combined.o','-o','bench');
   console.log('round,before_ns,after_ns,ratio');
   process.stdout.write(cp.execFileSync(path.join(temp,'bench')));
  }
 }
}finally{fs.rmSync(temp,{recursive:true,force:true})}
