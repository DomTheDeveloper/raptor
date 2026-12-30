'use strict';
// Compare the new checked entry with the VM across lane boundaries, signed
// extrema and rejected mismatched lengths. Keep the generated buffers tight.
const assert=require('node:assert/strict'),cp=require('node:child_process');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const engine=require('../src/engine'),fast=require('../src/fast'),vm=require('../src/vm');
const cases=[
`def simple(a: text):
    total = 3
    for x in a:
        if x >= 15:
            total += x
    peak = 0
    for z in a:
        peak = max(peak,z)
    return total + peak`,
`def moments(a: i16[1025]):
    energy = 17
    high = -32768
    for x in a:
        v = x * x
        energy += v
    for y in a:
        if y > high:
            high = y
    low = 32767
    for z in a:
        low = min(low,z)
    return energy + high - low`,
`def indexed(a: text):
    s = 3
    for i, x in enumerate(a):
        v = x * (i % 17)
        s -= v
    t = -5
    for j in range(len(a)):
        if j % 3 == 1:
            t += a[j] * a[j]
    return t + s`,
`def paired(a: text, b: text):
    x = 0
    for p in a:
        if p < 127:
            x += p
        else:
            x -= p
    y = 1
    for q in b:
        y = max(y,q)
    return x + y`,
`def mixed(a: i16[1025], b: u8[513]):
    p = 0
    for u in a:
        p += u * u
    q = 5
    for j in range(len(b)):
        q += (j % 5) * b[j]
    return p - q`,
`def many(a: text):
    s = 2
    for i in range(len(a)):
        s += a[i] / 3
    m = 0
    for x in a:
        m = max(m,x)
    t = -3
    for y in a:
        if y >= 50:
            t -= y
        else:
            t += 1
    k = 0
    for j, u in enumerate(a):
        k += (j % 17) * u
    return s + t + k + m`
];
const marker='// Raptor joined ';
const misses=[
  cases[0].replace('peak = 0','peak = total'),
  cases[0].replace('max(peak,z)','max(peak,z+total)'),
  cases[0].replace('peak = max(peak,z)','total += z'),
  cases[0].replace('total += x','total = 2 * total + x'),
  cases[0].replace('total += x','total += x * 1000000000000000'),
  cases[0].replace('total += x','total += peak_value(x)').replace('def simple',
    'def peak_value(z: int):\n    return z * 2\ndef simple')
];
for(const src of misses)assert(!fast(engine.compile(src)).includes(marker),src);
const statements=[],functions=[],rows=[];
let seed=729;
const rand=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
for(const [i,src] of cases.entries()){
  const fn=engine.compile(src),name='raptor_joins'+i,code=fast(fn,name);
  assert.ok(code.includes(marker),src+'\n'+code);
  assert.equal((code.match(/Raptor AVX2 loop vectorizer/g)||[]).length,1);
  const cells=fn[0].params.map(p=>fast.cell(p));
  const paths=code.split('using LvVec = ').slice(1);
  assert(paths.length>0);
  for(const block of paths)
    assert.equal((block.match(/__builtin_memcpy\(&lvRaw/g)||[]).length,cells.length);
  functions.push(code);
  const inputs=cells.map((c,k)=>'auto a'+k+'=read<'+c.type+'>(n);');
  const args=cells.flatMap((c,k)=>['n ? a'+k+'.get()+1 : nullptr','n']);
  statements.push('case '+i+': { '+inputs.join(' ')+' ok = '+name+'_try('+args.join(', ')+', &out); break; }');
  for(const n of [...Array.from({length:41},(_,j)=>j),63,64,65,127,128,129,255,256,257,511,512,513]){
    for(let pattern=0;pattern<4;pattern++){
      const arrays=cells.map(({lo,hi},k)=>Array.from({length:n},(_,j)=>
        Number(pattern===0?lo:pattern===1?hi:pattern===2?((j+k)%2?lo:hi):lo+BigInt(rand())%(hi-lo+1n))));
      const ans=vm.execute(fn,arrays);
      assert.ok(ans.ok,ans.message);
      rows.push([i,n,ans.value,...arrays.flat()].join(' '));
    }
  }
}
// The matcher must check executable progression, including compiler-generated
// ordinals. Any refusal must leave the output stream untouched.
const join=require('../src/joinloops');
for(const mutate of [
    f=>f.body.find(s=>s.counts).e.v=1n,
    f=>f.body.find(s=>s.k==='while').e.op='<=',
    f=>f.body.find(s=>s.k==='while').body.at(-1).e.b.v=2n,
    f=>f.body.find(s=>s.k==='while').body.at(-1).fit=[{check:true}],
    f=>f.params[0].changed=true,
    f=>f.body[0].domain=[-1n,64n]
]){
  const f=engine.compile(cases[2])[0];
  const env=new Map([['a',{...fast.cell(f.params[0]),id:'w0',size:{id:'w0n',lo:0n,hi:1025n}}]]);
  mutate(f);
  assert.equal(join(f,env,()=>assert.fail('partial emission')),false);
}
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-join-'));
try{
  const cpp=path.join(tmp,'test.cpp'),exe=path.join(tmp,'test');
  fs.writeFileSync(cpp,functions.join('\n')+String.raw`
#include <iostream>
template<typename T> std::unique_ptr<T[]> read(int n) {
    std::unique_ptr<T[]> a(new T[n+1]);
    for(int j=0;j<n;++j){
        int64_t x;
        if(!(std::cin>>x)||int64_t(T(x))!=x)std::abort();
        a[j+1]=T(x);
    }
    return a;
}
int main(){
    int which,n;
    int64_t want,out=0;
    while(std::cin>>which>>n>>want){
        bool ok=false;
        switch(which){
`+statements.join('\n')+String.raw`
          default: return 3;
        }
        if(!ok||out!=want){
            std::cerr<<which<<" n="<<n<<" want="<<want<<" got="<<out<<'\n';
            return 4;
        }
    }
    out=123;
    uint8_t a[]={4,5,6,7,8};
    if(raptor_joins3_try(a,4,a,5,&out)||out!=123) return 5;
    if(raptor_joins3_try(a,5,a,4,&out)||out!=123) return 6;
    if(raptor_joins3_try(nullptr,-1,nullptr,-1,&out)||out!=123) return 7;
    if(raptor_joins4_try(nullptr,514,nullptr,514,&out)||out!=123) return 8;
    if(!raptor_joins3_try(a,5,a,5,&out)||out!=38) return 9;
}
`);
  for(const flags of [[],['-DRAPTOR_NO_AVX2'],['-march=native','-DRAPTOR_VECTOR_BITS=512']]){
    const sanitize=process.env.SANITIZE?['-fsanitize=address,undefined','-fno-sanitize-recover=all','-no-pie']:[];
    cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-Wall','-Wextra','-Werror',...flags,...sanitize,cpp,'-o',exe],{stdio:'inherit'});
    cp.execFileSync(exe,[],{input:rows.join('\n')+'\n',stdio:['pipe','inherit','inherit']});
  }
  console.log('PASS',cases.length,'joined kernels,',rows.length,'VM checks per build, AVX2, scalar and native wide preference, mismatched lengths, bounds, aliases and refusals.');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
