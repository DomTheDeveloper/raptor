'use strict';
// node certified/tests/storage-perf.js [--verify] [--json]
// Time the checked word entry, including initialization, scattered edits,
// a weighted scan of all 1024 rows, and committing the caller's output.
const assert=require('node:assert/strict'),cp=require('node:child_process');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const E=require('../src/engine'),fast=require('../src/fast'),storage=require('../src/storage');
for(const arg of process.argv.slice(2))assert.ok(['--verify','--json'].includes(arg),'unknown option '+arg);
const rounds=process.argv.includes('--verify')?0:21,reps=8,rows=1024,seed=39217;
const variants=['packed','unpacked','handCpp'];
const flags=['-std=c++17','-O3','-march=native','-DNDEBUG'];
const cxx=process.env.CXX||'g++';
const programs=[
  {
    name:'bits',writes:256,packedBytes:128,columns:1,
    source:`def flags(i: UInt(10), v: UInt(8)):
    xs: Bits(1024) = v % 2
    for j in range(256):
        xs[(i + j * 137) % 1024] = (j + v) / 8 % 2
    total = 0
    for j in range(1024):
        total += (j + 1) * xs[j]
    return total`,
    hand:`uint8_t xs[128];
    std::fill_n(xs,128,(v & 1) ? 255 : 0);
    for(unsigned j=0;j<256;j++){
      const unsigned k=(i+137*j)&1023, b=k%8;
      auto& x=xs[k/8];
      x=(x & ~(1u << b)) | ((((j+v)>>3)&1u) << b);
    }
    for(unsigned j=0;j<1024;j++)total+=(j+1)*((xs[j/8]>>(j%8))&1);`,
    expected(i,v){
      const xs=Array(rows).fill(v%2);
      for(let j=0;j<256;j++)xs[(i+j*137)%rows]=Math.floor((j+v)/8)%2;
      return xs.reduce((sum,x,j)=>sum+(j+1)*x,0);
    }
  },
  {
    name:'pixel',writes:512,packedBytes:1024,columns:4,
    source:`record RGB:
    r: UInt(3)
    g: UInt(2)
    b: UInt(2)
record Pixel:
    rgb: RGB
    alpha: Bit
def shade(i: UInt(10), v: UInt(8)):
    xs: Array(Pixel, 1024) = Pixel(RGB(v % 8, v / 8 % 4, v / 32 % 4), v / 128)
    for j in range(256):
        k = (i + j * 137) % 1024
        xs[k].rgb.r = (j + v) % 8
        xs[(k + 11) % 1024].alpha = (j + v) / 8 % 2
    total = 0
    for j in range(1024):
        total += (j + 1) * (2 * xs[j].rgb.r + 3 * xs[j].rgb.g + xs[j].rgb.b + 30 * xs[j].alpha)
    return total`,
    hand:`uint8_t xs[1024];
    std::fill_n(xs,1024,((v&7)<<5) | (v&24) | ((v>>4)&6) | (v>>7));
    for(unsigned j=0;j<256;j++){
      const unsigned k=(i+137*j)&1023, a=(k+11)&1023;
      xs[k]=(xs[k]&31) | (((j+v)&7)<<5);
      xs[a]=(xs[a]&254) | (((j+v)>>3)&1);
    }
    for(unsigned j=0;j<1024;j++){
      const unsigned x=xs[j];
      total+=(j+1)*(2*(x>>5)+3*((x>>3)&3)+((x>>1)&3)+30*(x&1));
    }`,
    expected(i,v){
      const xs=Array.from({length:rows},()=>({r:v%8,g:Math.floor(v/8)%4,
        b:Math.floor(v/32)%4,a:Math.floor(v/128)}));
      for(let j=0;j<256;j++){
        const k=(i+j*137)%rows;
        xs[k].r=(j+v)%8;
        xs[(k+11)%rows].a=Math.floor((j+v)/8)%2;
      }
      return xs.reduce((sum,x,j)=>sum+(j+1)*(2*x.r+3*x.g+x.b+30*x.a),0);
    }
  }
];

// The control changes just the planner, and only while lowering this program.
function control(source,symbol){
  const compiled=E.compile(source),plan=storage.plan;
  try{
    storage.plan=()=>new Map();
    return fast(compiled,symbol);
  }finally{storage.plan=plan}
}

const code=[],names=[];
const benchmarks=programs.map(({name,source,hand,packedBytes,columns,writes})=>{
  const symbols=variants.map(v=>'raptor_'+name+'_'+v);
  names.push(...symbols.map(s=>s+'_try'));
  const packed=fast(E.compile(source),symbols[0]),unpacked=control(source,symbols[1]);
  assert.match(packed,/packed storage/);
  assert.doesNotMatch(unpacked,/packed storage/);
  // Both handwritten totals fit even for the maximum pixel value.
  // (14 + 9 + 3 + 30) * 1024 * 1025 / 2 < 2^32.
  const cpp=`static inline bool ${symbols[2]}_try(int64_t index,int64_t value,int64_t* out){
    if(!out || index<0 || index>1023 || value<0 || value>255)return false;
    const unsigned i=index,v=value;
    uint32_t total=0;
    ${hand}
    *out=total;
    return true;
  }`;
  const kernels=[packed,unpacked,cpp];
  code.push(...kernels);
  const arrays=kernels.map(k=>Array.from(k.matchAll(/uint8_t \w+\[(\d+)\];/g),m=>Number(m[1])));
  assert.deepEqual(arrays,[[packedBytes],Array(columns).fill(rows),[packedBytes]]);
  return {name,writes,storageBytes:arrays.map(a=>a.reduce((x,y)=>x+y))};
});

// Vary every starting index and cover all byte values four times. Send
// inputs and independent JS answers at runtime, outside the timed region.
const data=new Uint32Array(rows*(2+programs.length));
for(let i=0;i<rows;i++){
  const v=(73*i+Math.floor(i/256)*37)%256;
  data.set([i,v,...programs.map(p=>p.expected(i,v))],i*(2+programs.length));
}
code.push(`
#include <array>
#include <chrono>
#include <cstdio>
#include <numeric>
#include <random>
#include <stdexcept>
using Kernel=bool(*)(int64_t,int64_t,int64_t*);
static Kernel kernels[]={${names.join(',')}};
constexpr size_t N=${rows},K=std::size(kernels),reps=${reps},V=${variants.length};
constexpr int rounds=${rounds};
static uint32_t inputs[N][2+K/V];
static int64_t out[reps][N];
static void check(bool ok){if(!ok)throw std::runtime_error("storage verification failed");}

int main(){
  check(std::fread(inputs,1,sizeof(inputs),stdin)==sizeof(inputs));
  for(auto f:kernels){
    int64_t slot=-123;
    check(!f(0,0,nullptr));
    for(auto i:{-1,1024})check(!f(i,0,&slot)&&slot==-123);
    for(auto v:{-1,256})check(!f(0,v,&slot)&&slot==-123);
  }
  std::mt19937 rng(${seed});
  std::array<size_t,K> order;
  std::iota(order.begin(),order.end(),0);
  using Clock=std::chrono::steady_clock;
  // Two untimed warmups (one verification pass in --verify mode).
  for(int r=rounds?-2:-1;r<rounds;r++){
    std::shuffle(inputs,inputs+N,rng);
    std::shuffle(order.begin(),order.end(),rng);
    std::array<int64_t,K> ns;
    for(size_t k:order){
      const auto run=kernels[k];
      for(auto& page:out)std::fill_n(page,N,-1);
      const auto start=Clock::now();
      for(size_t j=0;j<reps;j++)for(size_t t=0;t<N;t++)
        check(run(inputs[t][0],inputs[t][1],&out[j][t]));
      const auto stop=Clock::now();
      ns[k]=std::chrono::duration_cast<std::chrono::nanoseconds>(stop-start).count();
      for(size_t j=0;j<reps;j++)for(size_t t=0;t<N;t++){
        const auto expected=inputs[t][2+k/V];
        if(out[j][t]!=expected){
          std::fprintf(stderr,"kernel %zu at (%u,%u) expected %u got %lld\\n",
            k,inputs[t][0],inputs[t][1],expected,(long long)out[j][t]);
          return 1;
        }
      }
    }
    if(r>=0)for(auto n:ns)std::printf("%lld\\n",(long long)n);
  }
}
`);

const work=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-storage-perf-'));
const options={cwd:work,encoding:'utf8',timeout:120000};
let compiler,samples;
try{
  compiler=cp.execFileSync(cxx,['--version'],options).split('\n')[0];
  cp.execFileSync(cxx,[...flags,'-x','c++','-','-o','bench'],{...options,input:code.join('\n')});
  const raw=cp.execFileSync(path.join(work,'bench'),[],{...options,input:data});
  samples=raw.trim()?raw.trim().split(/\s+/).map(Number):[];
  assert.equal(samples.length,rounds*names.length);
  assert.ok(samples.every(n=>Number.isSafeInteger(n)&&n>0));
}finally{fs.rmSync(work,{recursive:true,force:true})}

const median=a=>[...a].sort((x,y)=>x-y)[a.length>>1];
if(rounds)benchmarks.forEach((b,i)=>{
  b.trialNs=variants.map((_,j)=>samples.filter((_,k)=>k%names.length===i*variants.length+j));
  b.nsPerCall=b.trialNs.map(a=>median(a)/(rows*reps));
  b.pairedSpeedup=b.trialNs.slice(1).map(a=>median(a.map((x,r)=>x/b.trialNs[0][r])));
});
const report={compiler,flags,cpu:os.cpus()[0]?.model,arch:process.arch,node:process.version,
  rows,seed,reps,rounds,inputs:rows,variants,benchmarks};
if(process.argv.includes('--json'))console.log(JSON.stringify(report,null,2));
else{
  console.log('PASS',rows,'input pairs per kernel, invalid inputs and null output');
  if(rounds){
    console.log(compiler,flags.join(' '),report.cpu);
    console.table(benchmarks.map(b=>({case:b.name,packedNs:b.nsPerCall[0].toFixed(1),
      unpackedNs:b.nsPerCall[1].toFixed(1),handCppNs:b.nsPerCall[2].toFixed(1),
      unpackedOverPacked:b.pairedSpeedup[0].toFixed(3),cppOverPacked:b.pairedSpeedup[1].toFixed(3)})));
  }
}
