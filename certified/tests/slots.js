'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),cp=require('node:child_process');
const os=require('node:os'),path=require('node:path');
const E=require('../src/engine'),VM=require('../src/vm'),fast=require('../src/fast');
// Exercise planner exclusions even if an earlier frontend rejects a
// source program containing the equivalent escape or shadowing.
const planner=require('../src/slots');
{
  const a={k:'array',name:'a',exact:300,type:'int[300]'},b={...a,name:'b'};
  const plan=(body,cfg={},saved={})=>planner.plan({params:[],...cfg},body,fast.cell,
    {views:new Map(),hand:null,...saved});
  assert.equal(plan([a,b]).get(b),'a');
  for(const flag of ['rc','grows','object','view','grid']) {
    assert.equal(plan([{...a,[flag]:true},b]).size,0);
    assert.equal(plan([a,{...b,[flag]:true}]).size,0);
  }
  for(const escape of [{k:'rcMove',from:'a'}, {k:'part',name:'a'},
      {k:'call',args:[{k:'name',name:'a'}]}, {k:'unpack',names:['a']},
      {k:'while',body:[{k:'array',name:'a'}]}, {k:'while',view:{from:'a'}}])
    assert.equal(plan([a,escape,b]).size,0);
  assert.equal(plan([a,b],{params:[{name:'a'}]}).size,0);
  assert.equal(plan([a,b],{deep:true}).size,0);
  assert.equal(plan([a,b],{},{hand:'b'}).size,0);
  assert.equal(plan([a,b],{},{views:new Map([['x','a']])}).size,0);
  const c={...a,name:'c',exact:120,type:'int[120]'};
  const d={...a,name:'d',exact:180,type:'int[180]'};
  const mixed=plan([a,d,{k:'put',name:'a'},c,b]);
  assert.equal(mixed.get(c),'d');
  assert.equal(mixed.get(b),'a');
}
const chain=`halt def main(x: int[0..127]) -> int:
    var a: int[=384] = x
    a[x] = 2*x
    let p = a[x]+a[127-x]
    var b: int[=192] = x + 7
    b[x] = p+1
    var t = 0
    for y in b:
        t += y
    var c: int[=320] = t
    c[x] = x
    return c[240] + c[x]`;
const packed=`halt def main(x: int[0..127]) -> int:
    var a: int[0..255][=128] = x
    a[x] = 200
    let p = a[x]
    var b: int[0..255][=128] = x
    b[x] = 50
    return b[x] + b[127-x] + p`;
const overlap=`halt def main(x: int[0..127]) -> int:
    var a: int[=144] = x
    var b: int[=144] = x+1
    var t = 0
    if x > 80:
        for y in a:
            t += y
    return b[x] + t`;
const borrowed=`def helper(a: int[=144]):
    return a[0]
halt def main(x: int[0..127]) -> int:
    var a: int[=144] = x
    let p = helper(a)
    var b: int[=144] = p
    return b[x] + p`;
const reuseAfterBranch=`halt def main(x: int[0..127]) -> int:
    var a: int[=144] = x
    var t = 0
    if x > 80:
        for y in a:
            t += y
    else:
        t = a[2]
    var b: int[=144] = t + 1
    return b[x] + t`;
const cases=[
  [chain,2], [packed,1], [overlap,0], [borrowed,0], [reuseAfterBranch,1],
  [packed.replace('var b: int[0..255]', 'var b: int[-128..127]'),0],
  [packed.replace('var b: int[0..255][=128]', 'var b: int[0..255][=129]'),0],
  [reuseAfterBranch.replace('t + 1','a[0] + 1'),0],
  [chain.replace('c[240] + c[x]','c[240] + c[x] + b[x]'),1],
  [chain.replace('c[240] + c[x]','c[240] + c[x] + a[x]'),0]
];
const code=['#include <cassert>'],body=['int main(){ int64_t out;'];
for (const [i,[src,count]] of cases.entries()) {
  const f=E.compile(src),name='raptor_slots'+i,native=fast(f,name);
  assert.ok(native.includes(name+'_try'),src);
  assert.equal((native.match(/reuse local storage/g)||[]).length,count,src);
  if(i===0)assert.equal((native.match(/std::vector<int64_t>/g)||[]).length,1);
  code.push(native);
  const values=[];
  for(let x=0;x<128;++x) {
    const v=VM.execute(f,[x]); assert.ok(v.ok,v.message); values.push(v.value);
  }
  body.push(`{const int64_t want[]={${values.join(',')}};
    for(int64_t x=0;x<128;++x) assert(${name}_try(x,&out)&&out==want[x]);
    out=-5;
    assert(!${name}_try(-1,&out)&&out==-5);
    assert(!${name}_try(128,&out)&&out==-5);
    assert(!${name}_try(20,nullptr));}`);
}
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-slots-'));
try {
  const exe=path.join(dir,'native');
  const sanitize=process.env.ASAN?'address,undefined':'undefined';
  cp.execFileSync(process.env.CXX||'g++',['-x','c++','-std=c++17','-O2','-Wall','-Wextra',
    '-Werror','-fsanitize='+sanitize,'-fno-sanitize-recover=all','-','-o',exe],
    {input:[...code,...body,'}'].join('\n')});
  cp.execFileSync(exe);
  console.log('PASS',cases.length*128,'VM comparisons,',cases.length*3,
    'rejections, reused vector and stack storage, live and aliased exclusions.');
}finally{fs.rmSync(dir,{recursive:true,force:true})}

// Optional timing control. Pass a prior certified directory as the sole argument.
if(process.argv[2]) {
  const root=path.resolve(process.argv[2]);
  const previous=require(path.join(root,'src/fast.js'));
  const parse=require(path.join(root,'src/engine.js'));
  const old=previous(parse.compile(chain),'raptor_prior');
  assert.equal((old.match(/std::vector<int64_t>/g)||[]).length,3);
  const replay=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-slots-time-'));
  try {
    const exe=path.join(replay,'timed');
    const program=`
#include <time.h>
#include <cstdio>
#include <cassert>
${old}
${code[1]}
using entry=bool(*)(int64_t,int64_t*);
static double now(){
  timespec ts;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts);
  return ts.tv_sec*1e9+ts.tv_nsec;
}
__attribute__((noinline)) double trial(entry f,int64_t &sum){
  sum=0;
  const double start=now();
  for(int k=0;k<65536;++k){
    int64_t y;
    if(!f((k*37)&127,&y)) std::abort();
    sum+=y;
  }
  return (now()-start)/65536;
}
int main(){
  int64_t a,b;
  trial(raptor_prior_try,a);trial(raptor_slots0_try,b);
  assert(a==b);
  puts("pair,prior_ns,slots_ns,ratio,checksum");
  for(int i=0;i<21;i++){
    double x,y;
    if(i&1){x=trial(raptor_prior_try,a);y=trial(raptor_slots0_try,b);}
    else{y=trial(raptor_slots0_try,b);x=trial(raptor_prior_try,a);}
    assert(a==b);
    printf("%d,%.5f,%.5f,%.5f,%lld\\n",i,x,y,x/y,(long long)a);
  }
}`;
    cp.execFileSync(process.env.CXX||'g++',['-x','c++','-std=c++17','-O3','-march=native',
      '-include','cstdlib','-','-o',exe],{input:program});
    process.stdout.write(cp.execFileSync(exe));
  }finally{fs.rmSync(replay,{recursive:true,force:true})}
}
