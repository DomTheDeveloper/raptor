'use strict';
// BENCH=1 additionally compares with the normal checked loop in the same binary.
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const path=require('node:path'),cp=require('node:child_process');
const E=require('../src/engine'),VM=require('../src/vm'),fast=require('../src/fast');
const emit=require('../src/emit'),jump=require('../src/recjump');
function source(update,output='x',params='n,x,d'){
  return `def go(${params}):
    if n <= 0:
        return ${output}
    return go(${update})`;
}
const cases=[
  source('n-1,x+d,d+3'),
  source('n-1,x+d,d+n'),
  source('n-2,x+d,d-5','2*x+d'),
  source('n-1,2*x-d,x'), // cyclic dependence with a vanishing second difference
  source('n-1,x-7,d*2'), // irrelevant exponentially growing state
  source('n-1,x+d,d','x','n: int[0..1000000], x: int, d: int'),
  source('x+d,n-1,d+4','x','x,n,d'),
  source('n-1,x+d,d+p,p+q,q+1','x','n,x,d,p,q'),
  source('n-3,x+2*d,d-2','x+n'),
  source('n-1,x+1,d','x+3*d+7')
];
const misses=[
  source('n-1,x*d,d'),source('n-1,x+x,d'),source('n-1,x%d,d','x','n,x,d: int[1..99]'),
  source('n-1,x+d,d+1','x*d'),source('n-1,x+d,d','x','n,x,d: int[1..99]'),
  source('n-1,x+d,d+1','x').replace('if n <= 0','if n <= 3')
];
const marker='Tail recurrence jump';
for(const s of misses)assert(!fast(E.compile(s)).includes(marker),s);
const sample=E.compile(cases[0]);
for(const key of ['requires','failures','assertions']){
  const fn={...sample[0],[key]:[{}]};
  assert(!jump(fn,new Map(),assert.fail,false));
}
assert(!fast(sample,'raptor_test',true).includes(marker));
const generated=emit(cases[0]).code;
assert(generated.includes(marker));
const dispatch=generated.slice(generated.indexOf(marker),generated.indexOf('const int64_t t ='));
assert(dispatch.includes('__builtin_add_overflow')&&!dispatch.includes('__builtin_mul_overflow'));
const cpp=['#include <cassert>','#include <iostream>','#include <time.h>'];
const checks=[],rows=[];
let seed=7;
function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
for(const [i,s] of cases.entries()){
  const f=E.compile(s),n=f[0].params.length,k='raptor_jump'+i;
  const code=fast(f,k);
  assert(code.includes(marker)&&!code.includes('for (')&&!code.includes('goto again'),s);
  cpp.push(code);
  for(let t=0;t<500;t++){
    const input=f[0].params.map(p=>p.name==='n'?
      (t<6?[0,1,2,3,4,5][t]:rng()%85-(p.domain?0:14)):rng()%181-90);
    const r=VM.execute(f,input.map(BigInt));
    assert(r.ok,r.message);
    rows.push(input.join(' ')+' '+r.value);
  }
  checks.push(`for(int t=0;t<500;++t){
      int64_t x[${n}],y,want;
      for(auto &v:x)assert(std::cin>>v);
      assert(std::cin>>want);
      assert(${k}_try(${f[0].params.map((_,j)=>'x['+j+']').join(',')},&y));
      assert(y==want);
  }`);
}
checks.push(`
  int64_t out=17;
  assert(!raptor_jump5_try(-1,0,0,&out) && out==17);
  assert(!raptor_jump5_try(1000001,0,0,&out) && out==17);
  assert(!raptor_jump0_try(2,INT64_MAX,1,&out) && out==17);
  assert(!raptor_jump0_try(1,INT64_MAX,1,&out) && out==17);
  assert(!raptor_jump0_try(1,INT64_MIN,-1,&out) && out==17);
  assert(!raptor_jump2_try(0,INT64_MAX,0,&out) && out==17);
  assert(!raptor_jump0_try(1,1,2,nullptr));
  assert(!raptor_jump7_try(INT64_MAX,0,1,1,1,&out) && out==17);
  assert(!raptor_jump0_try(0,1,2,nullptr));
  // These counts straddle the word-sized quadratic guard.
  assert(raptor_jump0_try(2147483647,0,0,&out) && out==6917529017977405443LL);
  assert(raptor_jump0_try(2147483648LL,0,0,&out) && out==6917529024419856384LL);
  // Intermediate overflows can cancel in the wide path.
  assert(raptor_jump0_try(2,INT64_MAX,INT64_MIN/2-1,&out) && out==0);
  assert(raptor_jump0_try(2,INT64_MIN,-1,&out) && out==INT64_MIN+1);
  // Last d+3 is unobserved. Compute only x+d from the old state.
  assert(raptor_jump0_try(1,INT64_MIN,INT64_MAX,&out) && out==-1);
  // The first projection is 2*INT64_MAX - INT64_MAX/2. It cannot
  // be narrowed before adding the first difference.
  assert(raptor_jump2_try(2,INT64_MAX,-(INT64_MAX/2),&out) && out==INT64_MAX/2-3);
  assert(raptor_jump8_try(1,3,2,&out) && out==5);
  assert(raptor_jump8_try(3,3,2,&out) && out==7);
  assert(raptor_jump8_try(4,3,2,&out) && out==5);
  assert(raptor_jump0_try(INT64_MIN,INT64_MIN,42,&out) && out==INT64_MIN);
  assert(raptor_jump4_try(1000000000000LL,24,1,&out) && out==24-7000000000000LL);
  assert(raptor_jump0_try(1000000000,0,1,&out) && out==1499999999500000000LL);
  assert(raptor_jump3_try(INT64_MAX,2,2,&out) && out==2);
  assert(raptor_jump5_try(1000000,INT64_MIN,0,&out) && out==INT64_MIN);`);
if(process.env.BENCH){
  const before=E.compile(cases[0]);
  // Remove only the marker that authorizes jumping. The lowered loop remains.
  delete before[0].body.at(-2).lowered;
  const loop=fast(before,'raptor_before');
  assert(loop.includes('for (;;)')&&!loop.includes(marker));
  cpp.push(loop);
  checks.push(`
  using Fn=bool(*)(int64_t,int64_t,int64_t,int64_t*);
  auto timed=[](Fn f,int trials) __attribute__((noinline)) {
    auto now=[](){
      struct timespec ts;
      assert(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)==0);
      return int64_t(ts.tv_sec)*1000000000+ts.tv_nsec;
    };
    uint64_t sum=0;
    auto start=now();
    for(int i=0;i<trials;++i){
      int64_t value=0,n=8192+(i&255),x=i&63,d=7+(i&31);
      assert(f(n,x,d,&value));
      assert(value==x+n*d+3*(n*(n-1)/2));
      sum+=value;
    }
    double elapsed=double(now()-start);
    assert(sum!=0);
    return elapsed/trials;
  };
  Fn f[2]={raptor_before_try,raptor_jump0_try};
  std::cout<<"trial,loop_ns,jump_ns,speedup\\n";
  for(int i=-1;i<21;++i){
    double t[2];
    for(int j=0;j<2;++j){
      int k=(i+j+2)%2;
      t[k]=timed(f[k],k?524288:4096);
    }
    if(i>=0)std::cout<<i<<','<<t[0]<<','<<t[1]<<','<<t[0]/t[1]<<'\\n';
  }`);
}
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-recjump-'));
try{
  const exe=path.join(dir,'check');
  const flags=process.env.BENCH?[]:['-fsanitize=undefined','-fno-sanitize-recover=all'];
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-march=native','-Wall','-Wextra',
    '-Werror',...flags,'-x','c++','-','-o',exe],{input:cpp.join('\n')+'\nint main(){\n'+checks.join('\n')+'\n}'});
  process.stdout.write(cp.execFileSync(exe,[],{input:rows.join('\n')+'\n'}));
  console.error('PASS 5000 recurrence VM comparisons, 23 boundary cases, 6 source refusals.');
}finally{fs.rmSync(dir,{recursive:true,force:true});}
