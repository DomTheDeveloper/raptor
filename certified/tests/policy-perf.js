'use strict';
// node certified/tests/policy-perf.js [--verify] [--json]
// Benchmark checked column kernels, including validation and result stores.
// All versions consume the same seeded permutation of all 65,536 byte pairs.
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const cp=require('node:child_process'),crypto=require('node:crypto');
const columns=require('../src/columns');
const verify=process.argv.includes('--verify'),json=process.argv.includes('--json');
for(const arg of process.argv.slice(2))assert.ok(['--verify','--json'].includes(arg),'unknown option '+arg);
const rows=65536,rounds=verify?0:21,reps=16,seed=52043;
const policies={
  Cycle:'lo + ((x - lo) % (hi - lo + 1) + (hi - lo + 1)) % (hi - lo + 1)',
  Limit:'min(hi, max(lo, x))',
  Checked:'x',
  Wide:'int(x)',
  Reset:'lo',
  Middle:'lo + (hi - lo) / 2'
};
// Each case gives the policy, its independent Raptor reference, handwritten
// C++ and a JavaScript oracle. Constructor names are never fed to the oracle.
const cases=[
  ['cycle_add','Cycle(u8)','x + y','Wrap(u8)',null,'(x + y) & 255u',(x,y)=>(x+y)%256],
  ['cycle_sub','Cycle(u8)','x - y','Wrap(u8)',null,'(x - y) & 255u',(x,y)=>(x-y+256)%256],
  ['cycle_clock','Cycle(Int(1, 12))','x + y','Wrap(Int(1, 12))',null,'1u + (x + y + 11u) % 12u',(x,y)=>(x+y)%12||12],
  ['limit_sub','Limit(u8)','x - y','Clamp(u8)',null,'x > y ? x - y : 0u',(x,y)=>Math.max(x-y,0)],
  ['limit_mul','Limit(u8)','x * y','Clamp(u8)',null,'std::min(x * y, 255u)',(x,y)=>Math.min(x*y,255)],
  ['checked_mean','Checked(u8)','(x + y) / 2','Fit(u8)',null,'(x + y) >> 1',(x,y)=>Math.floor((x+y)/2)],
  ['wide_add','Wide(u8)','x + y','Unlim(u8)',null,'x + y',(x,y)=>x+y],
  ['reset_add','Reset(u8)','x + y','u8','0 if x + y > 255 else x + y','x + y > 255u ? 0u : x + y',(x,y)=>x+y>255?0:x+y],
  ['middle_sub','Middle(u8)','x - y','u8','127 if x < y else x - y','x < y ? 127u : x - y',(x,y)=>x<y?127:x-y]
];
const sha=s=>crypto.createHash('sha256').update(s).digest('hex');
const flags=['-std=c++17','-O3','-march=native','-DNDEBUG'];
const cxx=process.env.CXX||'g++';
const preamble='#include <algorithm>\n#include <cstdint>\n#include <cstddef>\n#include <vector>\n#include <memory>\n#include <utility>';
const cpp=[preamble],units=new Map();
const functions=[],oracle=new Uint16Array(rows*cases.length);
const kernel=(t,body)=>'def f(x: u8, y: u8) -> '+t+':\n    return '+body+'\n';
const benchmarks=cases.map(([name,type,body,refType,refBody,formula,expected],index)=>{
  const p=type.split('(')[0];
  const source='policy '+p+'(x, lo, hi) = '+policies[p]+'\n'+kernel(type,body);
  const reference=kernel(refType,refBody||body);
  const digests=[source,reference].map(text=>{
    const stable=columns(text,'raptor_probe',0);
    assert.deepEqual(stable.info.intervals,[[0,255],[0,255]]);
    const slot=functions.length,symbol='raptor_batch_'+slot;
    cpp.push(columns(text,symbol,slot).code);
    functions.push(symbol);
    const digest=sha(stable.code);
    units.set(digest,stable.code);
    return digest;
  });
  const symbol='cpp_'+name;
  functions.push(symbol);
  // Validate before writing, as in Raptor. The bitwise union detects any
  // value with a bit above bit 7 in either unsigned input column.
  cpp.push(`extern "C" bool ${symbol}(const uint32_t* a,const uint32_t* b,int64_t* __restrict out,size_t n) {
    if(n && (!a || !b || !out))return false;
    uint32_t bad=0;
    for(size_t i=0;i<n;i++)bad |= a[i] | b[i];
    if(bad>255)return false;
    for(size_t i=0;i<n;i++){
      const uint32_t x=a[i],y=b[i];
      out[i]=${formula};
    }
    return true;
  }`);
  for(let i=0;i<rows;i++)oracle[index*rows+i]=expected(i>>>8,i&255);
  return {name,reference:refBody?'inline':refType,generatedCppSha256:digests,identical:digests[0]===digests[1]};
});
cpp.push(`
#include <array>
#include <chrono>
#include <cstdio>
#include <numeric>
#include <random>
#include <stdexcept>

using Kernel=bool(*)(const uint32_t*,const uint32_t*,int64_t*,size_t);
static Kernel kernels[]={${functions.join(',')}};
constexpr size_t N=${rows},K=std::size(kernels);
constexpr int rounds=${rounds},reps=${reps};
alignas(64) static uint32_t a[N],b[N],permutation[N];
alignas(64) static int64_t out[N];
static uint16_t expected[K/3][N];
static void check(bool pass){if(!pass)throw std::runtime_error("policy verification failed");}

int main(){
  check(std::fread(expected,1,sizeof(expected),stdin)==sizeof(expected));
  std::mt19937 rng(${seed});
  std::iota(permutation,permutation+N,0u);
  std::shuffle(permutation,permutation+N,rng);
  for(size_t i=0;i<N;i++){
    a[i]=permutation[i]>>8;
    b[i]=permutation[i]&255;
  }
  for(size_t k=0;k<K;k++){
    const auto run=kernels[k];
    check(run(nullptr,nullptr,nullptr,0));
    check(!run(a,b,nullptr,1));
    std::fill(out,out+N,-1);
    for(auto column:{a,b}){
      const auto old=column[N-1];
      column[N-1]=256;
      check(!run(a,b,out,N));
      check(std::all_of(out,out+N,[](int64_t v){return v==-1;}));
      column[N-1]=old;
    }
    check(run(a,b,out,N));
    for(size_t i=0;i<N;i++){
      const unsigned target=expected[k/3][permutation[i]];
      if(out[i]!=target){
        std::fprintf(stderr,"kernel %zu at (%u,%u) expected %u, got %lld\\n",k,a[i],b[i],target,(long long)out[i]);
        return 1;
      }
    }
  }
  using Clock=std::chrono::steady_clock;
  std::array<size_t,K> order;
  std::iota(order.begin(),order.end(),0);
  std::array<std::array<int64_t,K>,rounds> ns;
  for(int r=rounds?-2:0;r<rounds;r++){
    std::shuffle(order.begin(),order.end(),rng);
    for(const auto k:order){
      const auto run=kernels[k];
      const auto start=Clock::now();
      for(int j=0;j<reps;j++){
        check(run(a,b,out,N));
        asm volatile("" : : "r"(out) : "memory");
      }
      const auto stop=Clock::now();
      if(r>=0)ns[r][k]=std::chrono::duration_cast<std::chrono::nanoseconds>(stop-start).count();
      check(out[17]==expected[k/3][permutation[17]]);
    }
  }
  for(const auto &sample:ns)for(const auto n:sample)std::printf("%lld\\n",(long long)n);
}
`);
const work=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-policy-'));
const options={cwd:work,encoding:'utf8',timeout:120000};
const compiler=cp.execFileSync(cxx,['--version'],options).split('\n')[0];
let samples;
try{
  // Compare complete relocatable objects, with the same stdin filename,
  // public symbol and private namespace on each side. Hash every byte.
  // Identical generated sources share one compilation.
  const objects=new Map();
  for(const [digest,code] of units){
    cp.execFileSync(cxx,[...flags,'-x','c++','-c','-o','unit.o','-'],
      {...options,input:preamble+'\n'+code});
    objects.set(digest,sha(fs.readFileSync(path.join(work,'unit.o'))));
  }
  for(const b of benchmarks){
    b.objectSha256=b.generatedCppSha256.map(digest=>objects.get(digest));
    b.identicalObject=b.objectSha256[0]===b.objectSha256[1];
  }
  fs.writeFileSync(path.join(work,'bench.cpp'),cpp.join('\n'));
  cp.execFileSync(cxx,[...flags,'bench.cpp','-o','bench'],options);
  const raw=cp.execFileSync(path.join(work,'bench'),[],{...options,input:oracle});
  samples=raw.trim()?raw.trim().split(/\s+/).map(Number):[];
  assert.equal(samples.length,rounds*functions.length);
  assert.ok(samples.every(v=>Number.isSafeInteger(v)&&v>0));
}finally{fs.rmSync(work,{recursive:true,force:true})}

const median=xs=>[...xs].sort((a,b)=>a-b)[xs.length>>1];
// Require a median improvement beyond 3% and agreement in 75% of
// paired rounds. A timing tie is inconclusive, not proof of identity.
function compare(candidate,control,same){
  const ratios=candidate.map((v,i)=>control[i]/v),speedup=median(ratios);
  const consistent=test=>ratios.filter(test).length>=rounds*0.75;
  const outcome=same?'identical':speedup>1.03&&consistent(x=>x>1)?'win':
    speedup<1/1.03&&consistent(x=>x<1)?'loss':'tie';
  return {outcome,speedup};
}
if(rounds)benchmarks.forEach((b,i)=>{
  const ns=[0,1,2].map(j=>samples.filter((v,k)=>k%functions.length===3*i+j));
  b.trialNs=ns;
  b.nsPerRow=ns.map(v=>median(v)/(rows*reps));
  b.vsReference=compare(ns[0],ns[1],b.identicalObject);
  b.vsCpp=compare(ns[0],ns[2],false);
});
const report={compiler,flags,cpu:os.cpus()[0]?.model,arch:process.arch,node:process.version,
  rows,seed,reps,rounds,variants:['policy','reference','handCpp'],verifiedRows:rows*functions.length,benchmarks};
if(json)console.log(JSON.stringify(report,null,2));
else{
  console.log('PASS',report.verifiedRows,'native rows, invalid inputs and atomic rejection');
  console.log(benchmarks.filter(b=>b.identical).length+'/'+cases.length,'identical generated C++ kernels');
  console.log(benchmarks.filter(b=>b.identicalObject).length+'/'+cases.length,'identical native object files');
  if(rounds){
    console.log(compiler,flags.join(' '),report.cpu);
    console.table(benchmarks.map(b=>({case:b.name,reference:b.reference,
      policyNs:b.nsPerRow[0].toFixed(3),refNs:b.nsPerRow[1].toFixed(3),cppNs:b.nsPerRow[2].toFixed(3),
      vsReference:b.vsReference.outcome,vsCpp:b.vsCpp.outcome,cppOverPolicy:b.vsCpp.speedup.toFixed(3)})));
  }
}
