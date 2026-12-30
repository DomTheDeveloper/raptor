'use strict';
// SANITIZE=1 for ASan/UBSan (ASAN_OPTIONS=detect_leaks=0 under ptrace).
// BENCH=1 for an in-process comparison with
// exactly the same native compiler except for this one specialization.
const assert=require('node:assert/strict'),cp=require('node:child_process');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const E=require('../src/engine'),VM=require('../src/vm'),fast=require('../src/fast');
const emit=require('../src/emit'),standalone=require('../src/standalone');
const fixed=`def f(a,b):
    s = 11
    for i in range(-5, 8192):
        s += a*i+b
    return s`;
const dynamic=`def f(a,b,start,stop):
    s = 17
    t = b-9
    for i in range(start,stop):
        s += (i+2)*a-b
        t -= i*3+a
    return 2*s+t`;
const bounded=`def f(a: int[0..1000], n: int[0..1000000]):
    s = a
    for i in range(n):
        s += i*a+7
    return s`;
const triangle=`def f(n):
    s = 0
    for i in range(n):
        s += i
    return s`;
const bytes=`def f(buf: text):
    s = -3
    for x in buf:
        s += x
    t = 2
    for x in buf:
        t -= x*x
    return 2*s+t`;
const signed=bytes.replace('text','i16[10000]');
const triple=bytes.replace('    return 2*s+t',`    u = 11
    for v in buf:
        u += (v-127)*3
    return s+t-u`);
const affine='Collapsed affine range.',fused='Fused independent scans.';
const cpp=[],checks=[],data=[];
let count=0;
// Test the affine pass on checked loops. The normal frontend can already
// replace them with closed forms before this pass sees the program.
const loops=source=>E.compile(source,{optimize:false});
function kernel(source,name){
  const fns=loops(source),k='raptor_'+name,code=fast(fns,k);
  const scan=source.includes('in buf:');
  assert(code.includes(scan?fused:affine),source);
  if(scan)assert.equal(code.split('[pos]').length-1,1);
  else assert(!code.includes('for ('));
  cpp.push(code);
  return {k,fns};
}
function test(source,name,inputs,cell){
  const {k,fns}=kernel(source,name);
  const optimized=E.compile(source);
  for(const args of inputs){
    const r=VM.execute(fns,args);
    assert(r.ok,r.message);
    assert.equal(VM.execute(optimized,args).value,r.value);
    data.push((cell?args[0].length+' '+args[0].join(' '):args.join(' '))+' '+r.value);
    ++count;
  }
  const indices=fns[0].params.map((_,i)=>'a['+i+']');
  checks.push(`for (int row=0; row<${inputs.length}; ++row) {
    int64_t expected, out=27;
    ${cell?`size_t n; std::cin >> n;
    std::vector<${cell}> data(n+1);
    for(size_t i=1;i<=n;++i){int64_t x; std::cin>>x; data[i]=${cell}(x);}`:
    `int64_t a[${indices.length}]; for(auto &x:a) std::cin>>x;`}
    assert(std::cin>>expected);
    assert(${k}_try(${cell?'data.data()+1,n':indices.join(',')},&out));
    assert(out==expected);
  }`);
}

const small=[];
for(let i=-7;i<=7;++i)for(let j=-9;j<=9;++j)small.push([i,j,i-3,j]);
test(dynamic,'dynamic',small.concat([[7,-2,1,4098],[-3,2,-8000,12]]));
test(fixed,'fixed',[[-7,8],[0,0],[1,-1],[37,-123456]]);
test(bounded,'bounded',[[0,0],[1,1],[1000,10000],[7,8192]]);
test(triangle,'triangle',[[-200],[0],[1],[2],[63],[65536]]);
const lens=[0,1,2,3,7,15,16,17,31,32,33,63,64,65,255,256,257,4095,4096,4097,8191,8192,8193];
for(const [src,name,type,lo,mod] of [
  [bytes,'bytes','uint8_t',0,256],[signed,'signed','int16_t',-32768,65536],
  [triple,'triple','uint8_t',0,256]
]){
  const args=lens.flatMap(n=>[
    [Array.from({length:n},(_,i)=>lo+((i*40503+2001)%mod))],
    [Array(n).fill(lo)],[Array(n).fill(lo+mod-1)]
  ]);
  test(src,name,args,type);
}

// Invalid shape, live checks, aliasing, non-affine and dependent updates
// must not leave partial C++ behind when falling through to the old path.
for(const s of [
  dynamic.replace('(i+2)*a-b','i*i'),
  dynamic.replace('i*3+a','s+i'),
  dynamic.replace('t -= i*3+a','s += b'),
  dynamic.replace('s += (i+2)*a-b','s = s*2+i'),
  dynamic.replace('(i+2)*a-b','(i+2)*a/2-b'),
  bytes.replace('t -= x*x','t -= s*x'),
  bytes.replace('t = 2','t = s'),
  bytes.replace('buf: text','buf: text, start').replace('s = -3','s = start'),
  bytes.replace('t -= x*x','s -= x*x'),
  bytes.replace('t -= x*x','t -= t*x'),
  bytes.replace('buf: text','buf: text, more: text').replace('for x in buf:\n        t','for x in more:\n        t'),
  bytes.replace('x*x','x*9223372036854775807')
]){
  const code=fast(loops(s));
  assert(!code.includes(affine)&&!code.includes(fused),s);
}
for(const mutate of [
  f=>f.body[0].domain=[0n,20n],
  f=>f.body[0].num={how:'wrap'},
  f=>f.body[1].fit=[{check:true}],
  f=>f.body[2].e.op='<=',
  f=>f.body[2].body[0].e.b.check=true,
  f=>f.body[2].body[1].e.b.v=2n,
  f=>f.body[2].body[0].e.b.within={how:'clamp'},
  f=>f.body[2].body[0].e.b.wraps=true,
  f=>f.body[3].e.flow=true
]){
  const [f]=loops(triangle);
  mutate(f);
  let emitted=false;
  assert.equal(require('../src/collapse')(f,new Map([['n',{id:'n',lo:0n,hi:1024n}]]),()=>{emitted=true}),false);
  assert(!emitted);
}
assert(E.compile(bounded)[0].rangeSum);
assert(standalone(bounded,true).code.includes('foldResult'));
assert(standalone(bytes,true).code.includes(fused));
const full=emit(fixed);
assert(full.ok&&full.fast&&full.code.includes('33550321')&&full.code.includes('8197'));
assert(emit(dynamic).code.includes(affine));
assert(!emit(fixed,'raptor_run',{fast:false}).code.includes(affine));

const limits=`
  int64_t out=-71;
  assert(!raptor_dynamic_try(1,2,INT64_MIN,INT64_MAX,&out) && out==-71);
  assert(!raptor_fixed_try(INT64_MAX,1,&out) && out==-71);
  assert(!raptor_bounded_try(-1,0,&out) && out==-71);
  assert(!raptor_bounded_try(1001,10,&out) && out==-71);
  assert(!raptor_triangle_try(INT64_C(4294967297),&out) && out==-71);
  assert(!raptor_bytes_try(nullptr,-1,&out) && out==-71);
  assert(!raptor_bytes_try(nullptr,INT64_MAX,&out) && out==-71);
  assert(!raptor_signed_try(nullptr,10001,&out) && out==-71);
  assert(raptor_triangle_try(INT64_C(4294967296),&out) && out==INT64_C(9223372034707292160));
  assert(raptor_triangle_try(INT64_MIN,&out) && out==0);
  assert(raptor_bytes_try(nullptr,0,&out) && out==-4);
`;
let bench='';
if(process.env.BENCH){
  const entry=require.cache[require.resolve('../src/collapse')],saved=entry.exports;
  try{
    entry.exports=()=>false;
    for(const [src,name] of [[bounded,'range'],[bytes,'scan']]){
      const baseline=fast(loops(src),'raptor_old_'+name);
      assert(baseline.includes('for (')&&!baseline.includes(affine)&&!baseline.includes(fused));
      cpp.push(baseline);
    }
  }finally{entry.exports=saved}
  bench=`
  std::vector<uint8_t> a(1<<20);
  for(size_t i=0;i<a.size();++i)a[i]=uint8_t((i*37)^i);
  auto range=[](auto fn,int i,int64_t *r){return fn(1+i%1000,32768,r);};
  auto scan=[&](auto fn,int i,int64_t *r){a[0]=uint8_t(i);return fn(a.data(),a.size(),r);};
  auto compare=[](const char *name,auto op,auto before,auto after,int oldN,int newN){
    int64_t first,second;
    assert(op(before,7,&first)&&op(after,7,&second)&&first==second);
    auto time=[&](auto fn,int n){
      volatile decltype(fn) target=fn;
      uint64_t checksum=0;
      auto t=std::chrono::steady_clock::now();
      for(int i=0;i<n;++i){
        int64_t r;
        if(!op(target,i,&r))std::abort();
        checksum+=uint64_t(r);
      }
      const auto elapsed=std::chrono::steady_clock::now()-t;
      if(!checksum)std::abort();
      return std::chrono::duration<double,std::nano>(elapsed).count()/n;
    };
    double old[7],current[7];
    for(int i=0;i<7;++i) {
      if(i%2)current[i]=time(after,newN);
      old[i]=time(before,oldN);
      if(!(i%2))current[i]=time(after,newN);
    }
    std::sort(old,old+7); std::sort(current,current+7);
    std::cout<<name<<" median ns/call before="<<old[3]<<" after="<<current[3]
             <<" speedup="<<old[3]/current[3]<<"x"<<std::endl;
  };
  compare("range(32768)",range,raptor_old_range_try,raptor_bounded_try,512,1<<20);
  compare("2 x 1MiB scans",scan,raptor_old_scan_try,raptor_bytes_try,24,24);`;
}
cpp.push(`#include <iostream>
#include <cassert>
#include <chrono>
int main(){
${checks.join('\n')}
${limits}
${bench}
}`);
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-collapse-'));
try{
  const build=(code,name,extra=[])=>{
    const exe=path.join(dir,name);
    const flags=['-std=c++17','-O3','-x','c++','-','-o',exe,...extra];
    if(process.env.SANITIZE)flags.push('-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer','-no-pie');
    cp.execFileSync(process.env.CXX||'g++',flags,{input:code,stdio:['pipe','inherit','inherit']});
    return exe;
  };
  const result=cp.execFileSync(build(cpp.join('\n'),'native'),[],{input:data.join('\n')+'\n',encoding:'utf8'});
  if(result)process.stdout.write(result);
  const args=[(1n<<63n)-1n,7n];
  const exact=VM.execute(E.take(fixed),args);
  assert(exact.ok&&exact.value>(1n<<63n));
  const gmp=build(full.code,'gmp',['-lgmpxx','-lgmp']);
  assert.equal(cp.execFileSync(gmp,args.map(String),{encoding:'utf8'}).trim(),String(exact.value));
  console.log('PASS',count,'VM comparisons, affine collapse, signed scan fusion, guards and GMP retry.');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
