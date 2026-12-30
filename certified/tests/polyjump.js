'use strict';
// Generate from checked source, then compare the word kernel with the original VM.
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const path=require('node:path'),cp=require('node:child_process');
const R=require('../src/engine'),VM=require('../src/vm'),fast=require('../src/fast');
const jump=require('../src/polyjump'),small=require('../src/standalone');
const read=name=>fs.readFileSync(path.join(__dirname,'../../examples/live',name+'.rap'),'utf8');
const cases=['pair-distance','panel','trajectory','sampling','shift-pay','signal-energy',
  'recursive-power','three-phase','reversal'].map(read);
const marker='Polynomial jump';
for(const source of cases){
  const artifact=small(source,true);
  assert.equal(artifact?.symbolic?.kind,'polynomial-jump');
  assert(!artifact.frozen && artifact.code.includes(marker));
}
assert.deepEqual(small(read('signal-energy'),true).symbolic.helpers,['sample','squared']);
assert.equal(small(read('trajectory'),true).symbolic.degree,5);
assert.deepEqual(small(read('pair-distance'),true).symbolic.pairedRoots,[-1,0]);
// Summing j² moves the two triangular roots over by one. At n=0 the
// subtraction uses -1 represented as an unsigned word.
const shifted=read('pair-distance').replace('(i-j)*(i-j)','j*j');
const shiftedArtifact=small(shifted,true);
assert.deepEqual(shiftedArtifact.symbolic.pairedRoots,[0,1]);
assert(shiftedArtifact.code.includes('pjHalf1 = pjHalf0 - '));
cases.push(shifted);
const cubes='def cubes(n: int[0..60000]):\n    total=0\n    for x in range(n):\n        total+=x*x*x\n    return total';
assert.deepEqual(small(cubes,true).symbolic.pairedRoots,[0,0]);
assert(!small(cubes.replace('60000','100000'),true));
cases.push(cubes);
assert.equal(small(read('three-phase'),true).symbolic.period,3);
assert.equal(small(read('sampling'),true).symbolic.stride,'3');
assert.equal(small(read('panel'),true).symbolic.innerDegree,3);

function accepts(f){
  const fn=f.at(-1);
  const scope=new Map(fn.params.map((p,i)=>[p.name,{id:'w'+i,lo:p.domain?.[0]??-100n,hi:p.domain?.[1]??100n}]));
  const lines=[];
  const ok=jump(fn,scope,s=>lines.push(s),false,fast.lit,f);
  if(!ok)assert.deepEqual(lines,[]);
  return ok;
}
// Exercise this pass on source loops even when rangefold would run first.
const original=src=>R.compile(src,{optimize:false});
const exponential=original('def f(n: int[0..200]):\n    t=1\n    for i in range(n):\n        t=t*2\n    return t');
assert(!accepts(exponential));
const signal=original(read('signal-energy'));
for(const flag of [{service:true},{mode:'may'},{requires:[{}]},{externalIO:true},{risky:true},{assertions:[{}]}]){
  const f=structuredClone(signal);
  Object.assign(f.at(-1),flag);
  assert(!accepts(f));
}
for(const change of [
  f=>f[0].params[0].domain=[0n,10n],
  f=>f[0].body[0].e.op='/',
  f=>f[0].body[0].e.wraps=true,
  f=>f[0].body[0].e.check=true,
  f=>f.at(-1).body[0].domain=[0n,10n],
  f=>f.at(-1).body[2].body[0].e.b.need=true,
  f=>f.at(-1).body[2].body.at(-1).e.b.v=0n,
  f=>f.at(-1).body[2].body.at(-1).e.b.v=-1n]){
  const f=structuredClone(signal);change(f);assert(!accepts(f));
}
for(const change of [
  loop=>loop.body[0].e.v=1n,
  loop=>loop.body[1].body[1].e.b.v=2n,
  loop=>loop.body[1].e.b={k:'name',name:'total'},
  loop=>loop.body[1].body[0].e.op='*',
  loop=>loop.body[1].body[0].e.b={k:'name',name:'total'},
  loop=>loop.body[1].e.b={k:'num',v:-1n}]){
  const f=original(read('pair-distance'));change(f[0].body.at(-2));assert(!accepts(f));
}
for(let a=-2;a<=2;a++)for(const step of [1,2,5]){
  cases.push(`def generated(n: int[0..1000], b: int[0..1000]):
    t = n
    x = b
    z = 0
    while t > 0:
        x += t * (5 - ${5-a})
        z += x*x - t*t*t
        t -= ${step}
    return z`);
}
cases.push('def negative(n: int[0..1000]):\n    z=0\n    for i in range(n):\n        z-=i*i\n    return z');
cases.push('def signed(n):\n    s=0\n    for i in range(n):\n        s+=i*i*i\n    return s');
cases.push('def alternating(n: int[0..1000], x: int[0..100]):\n    y=x\n    z=0\n    for i in range(n):\n        z+=y*i*i\n        y=13-y\n    return z');
let seed=343;
const rand=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
const cpp=['#include <cassert>','#include <iostream>'],checks=['int main(){'],rows=[];
const samples=96;
for(const [i,source] of cases.entries()){
  const f=original(source),fn=f.at(-1),id='raptor_case'+i,code=fast(f,id);
  assert(code.includes(marker)&&!code.includes('for (;;)')&&!code.includes('goto again'),source);
  cpp.push(code);
  const args=fn.params.map((p,j)=>'x['+j+']').join(',');
  for(let k=0;k<samples;k++){
    const inputs=fn.params.map((p,j)=>{
      const end=Number(p.domain?.[1]??1000n);
      return BigInt(Math.min(end,k<10?(k+j)%10:rand()%34));
    });
    const expected=VM.execute(f,inputs);
    assert(expected.ok);
    rows.push(inputs.join(' ')+' '+expected.value);
  }
  checks.push(`{
    int64_t x[${fn.params.length}],wanted,y;
    for(int k=0;k<${samples};++k){
      for(auto &v:x)std::cin>>v;
      std::cin>>wanted;
      assert(std::cin&&${id}_try(${args},&y)&&wanted==y);
    }
    y=79;
    assert(!${id}_try(${args},nullptr));
    ${fn.params[0].domain?'x[0]=-1;assert(!'+id+'_try('+args+',&y)&&y==79);':
      'x[0]=INT64_MAX;assert(!'+id+'_try('+args+',&y)&&y==79);x[0]=INT64_MIN;assert('+id+'_try('+args+',&y)&&y==0);'}
  }`);
}
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-poly-'));
try{
  const exe=path.join(tmp,'check');
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-march=native','-fsanitize=undefined',
    '-fno-sanitize-recover=all','-x','c++','-','-o',exe],{input:[...cpp,...checks,'}'].join('\n')});
  cp.execFileSync(exe,{input:rows.join('\n')+'\n'});
  console.log('PASS',cases.length,'programs,',rows.length,'VM comparisons, guard, overflow and refusal tests (UBSan)');
}finally{fs.rmSync(tmp,{force:true,recursive:true})}
