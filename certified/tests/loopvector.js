'use strict';
// Differential tests against the exact VM. The two builds share the source
// and data. SANITIZE=1 includes both address and undefined-behavior checks.
const assert=require('node:assert/strict'), fs=require('node:fs'), os=require('node:os');
const path=require('node:path'), cp=require('node:child_process');
const engine=require('../src/engine'), VM=require('../src/vm'), fast=require('../src/fast');
const vectorize=require('../src/loopvector'), emit=require('../src/emit'), standalone=require('../src/standalone');
const sources=[
`def weight(data: text):
    total = 9
    for x in data:
        total += x * x * x
    return total`,
`def clipped(data: text, pivot: u8):
    bias = pivot * 2 - 5
    score = 131
    for x in data:
        delta = x - bias
        if (x >= 11 and x <= 193) or delta < -120:
            if x % 7 != 1:
                score += min(600, delta * 3) + 4
            else:
                score -= max(-78, delta / 3)
        else:
            score += (delta * 7 - 19) % 13
    return score`,
`def combine(data: text, pivot: u8):
    seen = 0
    low = 1024
    high = -100
    for x in data:
        z = x * 2 - 25
        if z > 12 and x <= pivot:
            seen += z * x
            low = min(low, x)
        else:
            high = max(high, z)
    return high - low + seen`,
`def edges(data: text):
    lo = 300
    hi = -9
    for x in data:
        y = x * 3 - 105
        if y < lo:
            lo = y
        if hi <= y:
            hi = y
    return (hi - lo) * 2 + len(data)`,
`def piecewise(data: u8[90000]):
    total = 3
    for x in data:
        delta = x - 81 if x > 81 else 81 - x
        if delta < 45:
            delta = 2 * delta + 7
        total = delta + total
    return total`,
`def signed(data: text):
    tally = -17
    for x in data:
        z = x - 130
        tally += (z * z - 4700) / 13
        tally -= (x * 5 - 799) % 11
    return tally + 5`,
`def distance(data: text):
    tally = 0
    for x in data:
        tally += abs(x - 127)
    return tally`,
`def span(data: text):
    best = 12
    worst = -2
    for x in data:
        if x % 5 == 1:
            best = min(x - 30, best)
            worst = max(x, worst)
    return best * 1000 + worst`,
`def flush(data: text):
    total = 5
    for x in data:
        total += x * 8421504
    return total`,
`def signedlimit(data: text):
    total = 13
    for x in data:
        total -= x * 8421504
    return total`,
  ...['i8','u16','i16'].map(type=>`def measure(data: ${type}[90000]):
    total = 1
    hi = -29
    for x in data:
        delta = x - 5
        if delta % 3 != 1:
            total += delta / 2
        hi = max(hi, x)
    return total + hi`)
];
const marker='// Raptor AVX2 loop vectorizer';
const calls=[], kernels=[], rows=[];
let seed=1729;
function bytes(n,pattern,offset=0) {
  return Array.from({length:n},(_,j)=>{
    seed=(Math.imul(1664525,seed)+1013904223)>>>0;
    return [(j+offset)&255,0,255,seed>>>24][pattern];
  });
}
for (const [i,source] of sources.entries()) {
  const fns=engine.compile(source), name='raptor_map'+i, param=fns[0].params.length>1;
  const code=fast(fns,name);
  assert.ok(code.includes(marker),source);
  assert.ok(code.includes('target("avx2")'));
  assert.ok(code.includes('__builtin_cpu_supports("avx2")'));
  if (i===0 || i===1) {
    const cpp=emit(source);
    assert.ok(cpp.ok,cpp.message);
    assert.ok(cpp.code.includes(marker));
  }
  kernels.push(code);
  const {type,lo,hi}=fast.cell(fns[0].params[0]);
  calls.push(`case ${i}: {
      const auto storage=readArray<${type}>(n);
      const auto *p=n ? storage.get()+1 : nullptr;
      ok = ${name}_try(p,n,${param?'limit, ':''}&result);
      ${i===0?'if (result!=expected || !raptor_cli_try(p,n,&result)) return 5;':''}
      break;
  }`);
  function check(xs,pivot,full=false) {
    // Project zero and 255 to both endpoints of the physical element type.
    const scale=Number((hi-lo)/255n);
    if (!full) xs=xs.map(v=>v*scale+Number(lo));
    const answer=VM.execute(fns,param?[xs,pivot]:[xs]);
    assert.equal(answer.ok,true,answer.message);
    rows.push([i,xs.length,pivot,answer.value,...xs].join(' '));
  }
  if (hi-lo===65535n) check(Array.from({length:65536},(_,j)=>j+Number(lo)),0,true);
  for (let n=0;n<=35;++n) check(bytes(n,3),n%2?0:255);
  for (const pattern of [0,1,2,3]) check(bytes(257,pattern),129);
  for (let offset=0;offset<16;++offset) check(bytes(256,0,offset),47);
  for (const n of [1023,1024,1025,4113,32769,65539]) check(bytes(n,n%3===0?2:3),151);
}
assert.ok(kernels.some(s=>s.includes('16 lanes')));
assert.ok(kernels.some(s=>s.includes('8 lanes')));
const cli=fast(engine.compile(sources[0]),'raptor_cli',true);
assert.ok(cli.includes(marker) && cli.includes('defined(__AVX2__)'));
assert.ok(!cli.includes('__builtin_cpu_supports'));

const env=new Map([['data',{type:'uint8_t',id:'p',size:{id:'n'}}]]);
const misses=[
  sources[0].replace('x * x * x','total * x'),
  sources[0].replace('x * x * x','x * x * x * x * x'),
  sources[0].replace('total += x * x * x','if total > x:\n            total += 1'),
  sources[0].replace('total += x * x * x','total = x'),
  sources[0].replace('total += x * x * x','total += x\n        total = min(total, x)'),
  sources[0].replace('total += x * x * x','if x != 0:\n            total += 25 / x'),
  sources[0].replace('total += x * x * x','if x == 0:\n            return 7\n        total += 3'),
  sources[0].replace('return total','return total * total'),
  sources[0].replace('text','u32[100]'),
  sources[0].replace('total = 9','var total: wrap u8 = 9')
];
for (const source of misses) {
  const fn=engine.compile(source)[0];
  assert.equal(vectorize(fn,env,()=>assert.fail('partial output')),false,source);
}

const native=kernels.join('\n')+'\n'+cli+String.raw`
#include <iostream>
#include <memory>
template<typename T> std::unique_ptr<T[]> readArray(int n) {
    // Keep the final element exactly at the allocation boundary.
    std::unique_ptr<T[]> storage(new T[n+1]);
    for (int j=0;j<n;++j) {
        int value;
        if (!(std::cin >> value) || int(T(value))!=value) std::abort();
        storage[j+1]=T(value);
    }
    return storage;
}
int main() {
    int which, n, limit;
    int64_t expected;
    while (std::cin >> which >> n >> limit >> expected) {
        int64_t result=-1;
        bool ok;
        switch (which) {
`+calls.join('\n')+String.raw`
        default: return 3;
        }
        if (!ok || result!=expected) {
            std::cerr << which << " n=" << n << " expected=" << expected << " got=" << result << '\n';
            return 4;
        }
    }
    int64_t out=123;
    if (raptor_map0_try(nullptr,-1,&out) || out!=123) return 6;
    if (raptor_map0_try(nullptr,INT64_MAX,&out) || out!=123) return 7;
    if (raptor_map1_try(nullptr,0,256,&out) || out!=123) return 8;
#if !defined(RAPTOR_NO_AVX2) && (defined(__x86_64__) || defined(__i386__))
    if (__builtin_cpu_supports("avx2")) { std::cout << "AVX2"; return 0; }
#endif
    std::cout << "portable";
}
`;
const combined=`def combined(data: text):
    score = 0
    lo = 255
    hi = 0
    for x in data:
        if x < lo:
            lo = x
        if x > hi:
            hi = x
        if x >= 11:
            score += x * x
    return score + hi - lo`;
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'loopvector-'));
try {
  const cpp=path.join(tmp,'check.cpp'), exe=path.join(tmp,'check');
  fs.writeFileSync(cpp,native);
  const run=flags=>{
    const args=['-std=c++17','-O3','-Wall','-Wextra','-Werror',...flags,cpp,'-o',exe];
    if (process.env.SANITIZE) args.push('-fsanitize=address,undefined','-fno-sanitize-recover=all','-no-pie');
    cp.execFileSync(process.env.CXX||'g++',args,{stdio:'inherit'});
    return cp.execFileSync(exe,[],{input:rows.join('\n')+'\n',encoding:'utf8'}).trim();
  };
  const cpu=run([]);
  assert.equal(run(['-DRAPTOR_NO_AVX2']),'portable');
  const linux=process.platform==='linux' && process.arch==='x64';
  const builtins=combined.replace('if x < lo:\n            lo = x','lo = min(x, lo)')
    .replace('if x > hi:\n            hi = x','hi = max(x, hi)');
  assert.ok(standalone(builtins,linux)?.code.includes(marker));
  const program=standalone(combined,linux);
  assert.ok(program?.code.includes(marker));
  fs.writeFileSync(cpp,program.code);
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-march=native',
    ...(program.linuxCLI?['-nostdlib','-static','-fno-stack-protector']:[]),cpp,'-o',exe]);
  for (const input of ['', 'a', 'aZ!ö'.repeat(513)]) {
    const expected=VM.execute(engine.compile(combined),[input]);
    assert.equal(expected.ok,true);
    assert.equal(cp.execFileSync(exe,[input],{encoding:'utf8'}).trim(),String(expected.value));
  }
  console.log('PASS',sources.length,'text and array loops,',rows.length,'VM cases per build,',
    cpu,'dispatch and forced portable,',misses.length,'clean refusals and standalone CLI.');
} finally {
  fs.rmSync(tmp,{recursive:true,force:true});
}
