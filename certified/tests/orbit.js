'use strict';
// Compare generated kernels with the checked VM and with a separate
// binary lifting implementation for counts too large for interpretation.
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const path=require('node:path'),cp=require('node:child_process');
const R=require('../src/engine'),VM=require('../src/vm'),fast=require('../src/fast');
const orbit=require('../src/orbit'),discover=require('../src/orbitplan');
const read=name=>fs.readFileSync(path.join(__dirname,'../../examples/cycles',name+'.rap'),'utf8');
const MAX=(1n<<63n)-1n,TRILLION=1000000000000n;
let seed=7391;
const random=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;

// Build powers from the source-specific transitions below, without using
// the inferred graph, its merged states or its representation of state as a sum.
function lift(size,limit,move,weight){
  const powers=[Array.from({length:size},(_,x)=>{
    const y=move(x);
    return [y,weight?BigInt(weight(x,y)):0n];
  })];
  for(let k=2n;k<=limit;k*=2n){
    const prev=powers.at(-1);
    powers.push(prev.map(([y,sum])=>[prev[y][0],sum+prev[y][1]]));
  }
  return (x,n)=>{
    let sum=0n;
    for(let k=0;n;k++,n>>=1n)if(n&1n){
      const [y,delta]=powers[k][x];
      x=y;sum+=delta;
    }
    return weight?sum:BigInt(x);
  };
}

const cpp=[`#include <stdint.h>
#include <iostream>
#include <initializer_list>
#include <cstdlib>
struct Kernel { const char *name; bool (*run)(int64_t,int64_t,int64_t*); };
static void check(const char *test, int rows, std::initializer_list<Kernel> kernels) {
  while (rows--) {
    int64_t a,b,want;
    bool valid;
    if (!(std::cin >> a >> b >> valid >> want)) std::exit(2);
    for (auto k : kernels) {
      int64_t out = 79;
      bool ok = k.run(a,b,&out);
      if (ok != valid || out != want || k.run(a,b,nullptr)) {
        std::cerr << test << " " << k.name << "(" << a << "," << b << ") got "
                  << ok << " " << out << " expected " << valid << " " << want << "\\n";
        std::exit(1);
      }
    }
  }
}`],main=['int main(){'],rows=[];
let programs=0,kernels=0,checked=0,comparisons=0,guards=0;
function compare(name,source,move,weight,fallback=false){
  const program=R.take(source),fn=program.at(-1),id='raptor_test'+programs++;
  const reversed=fn.params[0].name==='seed';
  const [count,input]=reversed?fn.params.slice().reverse():fn.params;
  const limit=count.domain[1],size=Number(input.domain[1])+1,probe={},info={};
  const code=fast(program,id,false,probe,info);
  assert(code&&probe.complete,source);
  cpp.push(code);
  const variants=[`{"default",${id}_try}`];
  if(fallback){
    assert(discover(fn,program));
    assert.equal(orbit.compile(program,id),'');
    assert.equal(info.kind,'cycle-jump');
  }else{
    assert.equal(info.kind,'orbit-fold',source);
    assert.equal(info.instruction,weight?'ORBIT.SUM':'STATE.ADVANCE');
    assert.equal(info.count,count.name);
    assert.equal(info.states,size);
    for(const variant of ['compact','common','uniform','division']){
      const symbol=id+'_'+variant;
      const alternative=orbit.compile(program,symbol,null,null,variant);
      assert(alternative,source);
      if(name==='rotor')assert.notEqual(alternative.replace(symbol,id),code,variant+' had no effect');
      cpp.push(alternative);
      variants.push(`{"${variant}",${symbol}_try}`);
    }
  }
  const before=rows.length,oracle=lift(size,limit,move,weight);
  const args=(x,n)=>reversed?[BigInt(x),n]:[n,BigInt(x)];
  for(let x=0;x<size;x++){
    // Straddle the transient, wrap, and last complete period for every seed.
    const seen=new Map();
    let y=x;
    while(!seen.has(y)){seen.set(y,seen.size);y=move(y)}
    const d=BigInt(seen.get(y)),p=BigInt(seen.size)-d;
    const randomCount=((BigInt(random())<<32n)|BigInt(random()))%(limit+1n);
    const counts=new Set([0n,1n,2n,limit-1n,limit,randomCount]);
    for(const k of [d,d+p,limit-(limit-d)%p])
      for(const n of [k-1n,k,k+1n])counts.add(n);
    const sample=x%31===0||x===size-1;
    if(sample)for(const n of [7n,31n,127n])counts.add(n);
    for(const n of counts)if(n>=0n&&n<=limit){
      const a=args(x,n),want=oracle(x,n);
      if(sample&&n<=127n){
        const res=VM.execute(program,a);
        assert(res.ok,res.message);
        assert.equal(res.value,want,name+' '+a);
        checked++;
      }
      rows.push([...a,1,want].join(' '));
      comparisons+=variants.length;
    }
  }
  // A failed guard must leave the caller's output untouched.
  for(const [x,n] of [[0,-1n],[0,-MAX-1n],[0,limit+1n],[-1,0n],[size,1n],[MAX,limit]]){
    if(n>MAX)continue;
    rows.push([...args(x,n),0,79].join(' '));
    guards+=variants.length;
  }
  main.push(`check("${name}",${rows.length-before},{${variants.join(',')}});`);
  kernels+=variants.length;
  return info;
}

compare('rotor',read('rotor'),x=>(x<512?x*x+11:5*x+77)%1009,(x,y)=>y);
assert(compare('chain',read('chain'),x=>(x*x+7)%1009).recursive);
for(const name of ['orbit-loop','orbit-tail']){
  const info=compare(name,read(name),x=>(x%7===0?x*x+11:5*x+77)%1009,x=>x-500);
  assert.equal(info.recursive,name==='orbit-tail');
}

function loop(size,limit,body,state=false){
  return `def test(n: int[0..${limit}], seed: int[0..${size-1}]):
    x = seed
    ${state?'':'score = 0\n    '}for i in range(n):
        ${body}
    return ${state?'x':'score'}`;
}
// Seven is useful here because a rounded-up 64-bit reciprocal overestimates
// the quotient at INT64_MAX - 1. Check both sides of the safe cutoff.
for(const limit of [(1n<<64n)/7n,(1n<<64n)/7n+1n,MAX]){
  const info=compare('mixed-'+limit,loop(16,limit,`if x != 0:
            score -= x % 2
            x = x % 7 + 1`),x=>x?x%7+1:0,x=>-(x%2));
  assert.deepEqual(info.periods,[1,7]);
  assert.equal(info.reciprocal,limit*7n<(1n<<64n));
}
// The doubled prefix plus the largest scaled sum just fits in a signed
// word for MAX-2. At MAX the conservative bound must defer to cycle-jump.
const constantBody=`score -= 1
        x = (x+1) % 32`;
const constant=compare('constant',loop(32,MAX-2n,constantBody),x=>(x+1)%32,()=>-1);
assert.equal(constant.classes,1);
compare('bound',loop(32,MAX,constantBody),x=>(x+1)%32,()=>-1,true);
compare('singleton',loop(1,1n,`score += x - 4
        x = (x+1) % 1`),()=>0,()=>-4);
// Widen the period and the cycle identifier independently.
compare('ring',loop(257,MAX,'x = (x+1) % 257',true),x=>(x+1)%257);
compare('fixed',loop(384,TRILLION,`score += x - 100
        x = (x+0) % 384`),x=>x,x=>x-100);
compare('wide',loop(8,100000000n,`score += (x-4)*10000000000
        x = (x+1) % 8`),x=>(x+1)%8,x=>(x-4)*10000000000);
// A long tail exercises wide offsets and negative partial sums. A longer
// one exceeds the table budget and must still run via the cycle detector.
compare('tail',loop(380,MAX,`if x > 0:
            x -= 1`,true),x=>Math.max(0,x-1));
compare('oversize',loop(1009,TRILLION,`score += x
        if x != 0:
            x = (x+1008) % 1009`),x=>Math.max(0,x-1),x=>x,true);

for(let k=0;k<12;k++){
  const size=17+random()%79,a=1+random()%17,b=random()%size,c=random()%size;
  const state=k%3===0;
  const body=`if x < ${c}:
            x = (x*x + ${b}) % ${size}
        else:
            x = (${a}*x + 1) % ${size}`;
  compare('random-'+k,loop(size,TRILLION,body+(state?'':'\n        score += x - '+b),state),
    x=>(x<c?x*x+b:a*x+1)%size,state?null:(x,y)=>y-b);
}

const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-orbit-'));
try{
  const exe=path.join(tmp,'test');
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-Wall','-Wextra','-Werror',
    '-fsanitize=undefined','-fno-sanitize-recover=all','-x','c++','-','-o',exe],
    {input:[...cpp,...main,'}'].join('\n')});
  cp.execFileSync(exe,[],{input:rows.join('\n')+'\n',timeout:15000});
  console.log('PASS',programs,'programs,',kernels,'kernels,',checked,'VM checks,',
    comparisons,'compiled comparisons,',guards,'input guards and null outputs (UBSan)');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
