'use strict';
// Exercise the compiler and original checked VM on the same inputs.
const os=require('node:os'),path=require('node:path');
const fs = require("node:fs"), proc = require("node:child_process"), assert=require('node:assert/strict');
const E = require('../src/engine.js'), F=require('../src/fast.js'), VM=require('../src/vm.js'), CJ=require('../src/cyclejump.js');
const progs = [];
const read=f=>fs.readFileSync(path.join(__dirname,'../../examples/cycles/'+f+'.rap'),'utf8');
for (const f of ['chain','rotor']) progs.push(read(f));
progs.push(`def rotate(n: int[0..1000000000000], x: int[0..20], y: int[0..20]):
    if n <= 0:
        return x*21+y
    return rotate(n-1, y, (x+5*y+1)%21)`);
progs.push(`def mix(x):
    return ((x*3 - 19) % 17) / 2
def compute(n: int[0..1000000000], seed: int[0..99]):
    total = 17
    x = seed-50
    t = n
    while t > 0:
        t -= 1
        total += mix(x)
        x = mix(x*3+4)
    return total`);
progs.push(`def edge(n: int[0..9223372036854775807], seed: int[0..7]):
    total = -9223372036854775808
    x = seed
    for i in range(n):
        x = (x*x+1)%8
        total += 2
    return total`);
progs.push(`def edge(n: int[0..9223372036854775807], seed: int[0..7]):
    total = 9223372036854775807
    x = seed
    for i in range(n):
        x = (x*x+1)%8
        total += -2
    return total`);
let seed=532;
const next=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
for (let i=0;i<20;i++){
  let a=next()%23, c=next()%15, s=next()%3+2, first=next()%5, m=next()%9+2, n=next()%17+2;
  progs.push(`def mix(n: int[0..10000000000], seed: int[0..99]):
    x=seed-31
    y=seed+1
    total=seed+10
    for i in range(n):
        q = x
        x = y
        if q < ${first}:
            if x % 2 == 0:
                y = (q*${a} - x) % ${m}
            else:
                y = (q*x-${c}) % ${n}
        else:
            x = (${a} + q / 2) % ${n}
            y = (q-${c}*x) % ${m}
        total += x - y*${s}
    return total`);
}
for (const f of ['double','meter','rabbits','bounce','rota','signal']) progs.push(read(f));
const rotor=read('rotor');
progs.push(rotor.replace('total += x','total -= x').replace('return total','return total + x'));
progs.push(rotor.replace('total += x','total = (x + total) - 2'));
const refusals=[
  rotor.replace('x < 512','i < 512'),
  rotor.replace('x < 512','total < 512'),
  rotor.replace('total += x','total += x + i'),
  rotor.replace('1000000000000','9223372036854775807'),
  rotor.replace('1008','4000000000'),
  rotor.replace('total += x','total += x\n        total += 2'),
  rotor.replace('total += x','total += x\n        x = (x + total) % 1009'),
  rotor.replace('x < 512','x > 1').replace('x*x + 11','x*x + 11/x'),
  read('chain').replace('return x','return x+n')
];
function check(fn){
  const f=fn.at(-1),scope=new Map(f.params.map((p,i)=>[p.name,{id:'w'+i,lo:p.domain[0],hi:p.domain[1]}]));
  const out=[];
  assert.equal(CJ(f,scope,s=>out.push(s),F.lit,fn,{}),false);
  assert.deepEqual(out,[]);
}
for(const src of refusals)check(E.take(src));
for(const flag of [{externalIO:true},{service:true},{mode:'may'},{requires:[{}]}]){
  const fn=E.take(rotor);
  Object.assign(fn.at(-1),flag);
  check(fn);
}
const parts=['#include <stdint.h>','#include <iostream>','#include <cassert>'],main=['int main(){'],rows=[];

for(const [i,source] of progs.entries()){
  const f=E.take(source),fn=f.at(-1),id='raptor_p'+i,info={};
  const code=F.jumpCli(f,id,info);
  assert.equal(info.kind,'cycle-jump',source);
  parts.push(code);
  const args=fn.params.map((p,j)=>'v['+j+']');
  const N=90;
  for(let k=0;k<N;k++){
    const n=k<20?k:k<38?2**(k%9)+(k%2?1:-1):next()%731;
    const inputs=fn.params.map((p,j)=>j===0?BigInt(n):p.domain[0]+BigInt(next())%(p.domain[1]-p.domain[0]+1n));
    const res=VM.execute(f,inputs);assert(res.ok);rows.push([...inputs,res.value].join(' '));
  }
  main.push(`{
    int64_t v[${args.length}],expected,out=0;
    for(int k=0;k<${N};++k){
      for(auto &u:v)std::cin>>u;
      std::cin>>expected;
      assert(std::cin&&${id}_try(${args.join(',')},&out)&&out==expected);
    }
    out=79;
    v[0]=-1;
    assert(!${id}_try(${args.join(',')},&out)&&out==79);
    assert(!${id}_try(${args.join(',')},nullptr));`);
  if(i===4)main.push('assert('+id+'_try(INT64_MAX,0,&out)&&out==INT64_MAX-1);');
  if(i===5)main.push('assert('+id+'_try(INT64_MAX,7,&out)&&out==-INT64_MAX);');
  main.push('}');
}
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-cycles-'));
try{
  const exe=path.join(tmp,'audit');
  proc.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-fno-sanitize-recover=all',
    '-fsanitize=undefined','-x','c++','-','-o',exe],{input:[...parts,...main,'}'].join('\n')});
  proc.execFileSync(exe,[],{input:rows.join('\n')+'\n',timeout:10000});
  console.log('PASS',progs.length,'programs,',rows.length,'VM comparisons, 2 maximal counts,',
    refusals.length+4,'refusals, guards and simultaneous updates (UBSan)');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
