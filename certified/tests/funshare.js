'use strict';
// Optional argument is a prior compiler's certified/ directory for paired replay.
const assert=require('node:assert/strict'),cp=require('node:child_process'),fs=require('node:fs');
const path=require('node:path'),os=require('node:os'),E=require('../src/engine');
const W=require('../src/width'),VM=require('../src/vm'),fast=require('../src/fast');
const recover=`def product(x: u32, y: u64):
    return x * y
def recover(x: u32, y: u64):
    require y != 0
    return product(x,y) / y + 1`;
const mirror=`def forward(x: u64, y: u64):
    return x * y
def reverse(x: u64, y: u64):
    return y * x
def compare(x: u64, y: u64):
    return forward(x,y) - reverse(x,y)`;
const unpack=`def quotient(x: i32, y: i32):
    require y != 0
    return x / y
def last(x: i32, y: i32):
    require y != 0
    return x % y
def join(x: i32, y: i32):
    require y != 0
    return last(x,y) + y * quotient(x,y)`;
const mixed=`def mix(x: u8, y: u8):
    return min(x,y) * max(x,y)
def combine(x: u8, y: u8):
    return mix(x,y) + mix(y,x)`;
const minus=`def diff(x: i32, y: i32):
    return x - y
def order(x: i32, y: i32):
    return diff(x,y) - diff(y,x)`;
const capped=`def mul(x: wrap u8, y: wrap u8) -> wrap u8:
    return x*y
def query(x: u8, y: u8):
    require y != 0
    return mul(x,y) / y`;
const addback=`def add(x: i32, y: i32):
    return x + y
def restore(x: i32, y: i32):
    return add(x,y) - y`;
const subtract=`def diff(x: i32, y: i32):
    return x - y
def restore(x: i32, y: i32):
    return x - diff(x,y)`;
const plus=`def diff(x: i32, y: i32):
    return x - y
def restore(x: i32, y: i32):
    return y + diff(x,y)`;
const mod=recover.replace('/ y + 1','% y');
const I=[-(1n<<31n)-1n,-(1n<<31n),-3n,-1n,0n,1n,4n,(1n<<31n)-1n,1n<<31n];
const B=[-1n,0n,1n,3n,127n,128n,200n,254n,255n,256n];
const U=[0n,1n,2n,17n,1n<<32n,1n<<63n,(1n<<64n)-1n];
const cpp=['#include <cassert>'],body=['int main(){'];let checks=0;
for(const [i,[src,xs,ys,count]] of [[recover,[...I,4294967295n],U,1],[mirror,U,U,0],
    [unpack,I,I,0],[mixed,B,B,4],[minus,I,I,3],[addback,I,I,0],[plus,I,I,0],[subtract,I,I,0],
    [mod,[...I,4294967295n],U,0],[capped,B,B,null]].entries()){
  const tree=E.compile(src,{identities:false}),plan=W.callPlan(tree),label='raptor_share'+i;
  assert(plan,src);
  if(count!==null)assert.equal(plan.live.length,count,src);
  if(src===recover){
    const bad=structuredClone(tree); bad[0].domain=[0n,255n];
    assert.equal(W.callPlan(bad),null);
    const unguarded=structuredClone(tree);unguarded[1].params[1].nonzero=false;
    unguarded[1].demands=[];assert.equal(W.callPlan(unguarded),null);
  }
  const code=fast(tree,label);
  assert(code.includes('foldResult = ([]'),src);
  cpp.push(code);
  // Keep independently callable helper symbols visible to Clang's unused-function warning.
  for(const [,id] of code.matchAll(/static inline bool (raptor_\w+_try_h\d+)\(/g))
    body.push('(void)&'+id+';');
  for(const x of xs)for(const y of ys){
    const r=VM.execute(tree,[x,y]);checks++;
    body.push('{int64_t out=97;assert('+label+'_try('+W.literal(x)+','+W.literal(y)+',&out)=='+r.ok+'); assert(out=='+W.literal(r.ok?r.value:97n)+');}');
  }
}
body.push('}');
function run(source,flags){
  const dir=fs.mkdtempSync(path.join(os.tmpdir(),'funshare-'));
  try{
    const exe=path.join(dir,'test');
    cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-march=native','-x','c++','-','-o',exe,...flags],{input:source});
    process.stdout.write(cp.execFileSync(exe));
  }finally{fs.rmSync(dir,{recursive:true,force:true});}
}
run([...cpp,...body].join('\n'),['-Wall','-Wextra','-Werror','-fsanitize=undefined','-fno-sanitize-recover=all']);
console.log('PASS '+checks+' native/VM checks, helper contracts and nonzero obligations');
if(process.argv[2]){
  const old=require(path.resolve(process.argv[2],'src/emit'))(recover,'raptor_before');
  const now=require('../src/emit')(recover,'raptor_after');
  assert(old.ok&&now.ok&&old.fast&&now.fast);
  const start=now.code.indexOf('static inline bool raptor_after_try_h0(');
  assert(start>0);
  run(old.code.replace('int main(','int before_main(')+'\n'+now.code.slice(start).replace('int main(','int after_main(')+String.raw`
#include <time.h>
#include <cassert>
#include <algorithm>
#include <cstdio>
static double now(){timespec t;clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t);return t.tv_sec*1e9+t.tv_nsec;}
int main(){
 Z a[4096],b[4096],out;
 uint64_t state=117;
 auto gen=[&](){state=6364136223846793005ULL*state+1442695040888963407ULL;return state;};
 int rejected=0;
 for(unsigned i=0;i<4096;i++){
  a[i]=uint32_t(gen());b[i]=gen()|uint64_t(1);
  int64_t x=0,y=0;bool old=raptor_before_try(a[i].get_ui(),b[i].get_ui(),&x);
  rejected+=!old;
  assert(raptor_after_try(a[i].get_ui(),b[i].get_ui(),&y));
  assert(uint64_t(y)==a[i].get_ui()+1);
  assert(raptor_before_into(a[i],b[i],out).empty()&&out==y);
  assert(raptor_after_into(a[i],b[i],out).empty()&&out==y);
 }
 uint64_t check=0;
 auto run=[&](auto fn){
  uint64_t sum=0;double begin=now();
  for(int j=0;j<16;j++)for(int i=0;i<4096;i++){
   if(!fn(a[i],b[i],out).empty())abort();
   sum+=out.get_ui();
  }
  double end=now();if(check)assert(check==sum);check=sum;
  return (end-begin)/(4096*16);
 };
 run(raptor_before_into);run(raptor_after_into);
 double old[21],next[21],ratios[21];
 for(int i=0;i<21;i++){
  if(i%2){old[i]=run(raptor_before_into);next[i]=run(raptor_after_into);}
  else{next[i]=run(raptor_after_into);old[i]=run(raptor_before_into);}
  ratios[i]=old[i]/next[i];printf("%d,%.4f,%.4f,%.4f\n",i,old[i],next[i],ratios[i]);
 }
 for(auto p:{old,next,ratios})std::sort(p,p+21);
 printf("median %.4f ns vs %.4f ns, paired ratio %.4f, checksum %lu, original fallback %d/4096\n",old[10],next[10],ratios[10],check,rejected);
}
`,['-lgmpxx','-lgmp']);
}
