'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const cp=require('node:child_process'),R=require('../certified/src/engine');
const vm=require('../certified/src/vm'),fast=require('../certified/src/fast');
const fold=require('../certified/src/bitloops'),smart=require('../certified/src/smart');
const max=(1n<<63n)-1n;
function source(body,hi=max,loB=0n,hiB=hi){
  return `halt def scan(t: int[0..${hi}], u: int[${loB}..${hiB}]) -> int:
${body}
`;
}
const unary=step=>source(`    var v = t
    var acc = 0
    while v > 0:
${step}
        v = v / 2
    return acc`);
const width=unary('        acc += 1');
const leading=unary(`        if v % 2 == 0:
            acc = 0
        else:
            acc += 1`);
const trailing=unary(`        if v % 2 == 1:
            return acc
        acc += 1`);
const gray=unary(`        let z = v / 2
        if v % 2 != z % 2:
            acc += 1`);
const runs=source(`    var v = u
    var previous = 0
    var acc = 0
    while v > 0:
        var digit = v % 2
        if digit > previous:
            acc += 1
        previous = digit
        v = v / 2
    return acc`);
const distance=n=>source(`    var lhs = t
    var rhs = u
    var acc = 0
    var remaining = ${n}
    while remaining > 0:
        if lhs % 2 != rhs % 2:
            acc += 1
        lhs = lhs / 2
        rhs = rhs / 2
        remaining -= 1
    return acc`);
const interleave=n=>source(`    var lhs = u
    var rhs = t
    var remaining = ${n}
    var acc = 0
    var stride = 1
    while remaining > 0:
        acc += (lhs % 2 + 2 * (rhs % 2)) * stride
        stride *= 4
        lhs = lhs / 2
        rhs = rhs / 2
        remaining -= 1
    return acc`);
const multiply=source(`    var base = t
    var weight = u
    var acc = 0
    while weight > 0:
        if weight % 2 == 1:
            acc += base
        base *= 2
        weight = weight / 2
    return acc`,2147483647n);
const divide=(n,hi=max)=>source(`    var steps = ${n}
    var bit = ${1n<<BigInt(n-1)}
    var rest = t
    var result = 0
    while steps > 0:
        if rest >= u * bit:
            rest -= u * bit
            result += bit
        bit = bit / 2
        steps -= 1
    return result`,hi,1n,1000000n);

let cpp='#include <cassert>\n',checks='int main(){int64_t out;\n',kernels=0,cases=0;
function compare(src){
  const fns=R.compile(src),name='raptor_bits'+kernels++,kernel=fast(fns,name);
  assert(kernel.includes('const int64_t foldResult'),src);
  cpp+=kernel;
  const [[bottom,top],[lo,high]]=fns[0].params.map(p=>p.domain);
  const inputs=[0n,1n,2n,3n,4n,7n,8n,16n,17n,31n,63n,127n,255n,256n,257n,1023n,
    0x5555555555555555n,1n<<46n,1n<<62n,max-1n,max];
  const rows=[];
  function add(t,u){
    const r=vm.execute(fns,[t,u]);
    assert(r.ok);
    rows.push('{'+[t,u,r.value].map(fast.lit).join(',')+'}');
  }
  for(let i=0;i<inputs.length;i++){
    const t=bottom+inputs[i]%(top-bottom+1n),u=lo+inputs[inputs.length-1-i]%(high-lo+1n);
    add(t,u);add(t,lo);
  }
  add(top,high);add(top,lo);
  for(let i=0n;i<64n;i++)add(bottom+(i*2199023255551n)%(top-bottom+1n),lo+(i*i*1729n)%(high-lo+1n));
  cases+=rows.length;
  checks+='{const int64_t data[][3]={'+rows.join(',')+'};\n'+
    'for(const auto &row:data) assert('+name+'_try(row[0],row[1],&out) && out==row[2]);}\n';
  const bad=(x,y,out='&out')=>'out=37;assert(!'+name+'_try('+x+','+y+','+out+') && out==37);\n';
  checks+=bad(bottom-1n,1)+bad(1,lo-1n)+bad(1,1,'nullptr');
  if(top<max)checks+=bad(top+1n,1);
  if(high<max)checks+=bad(1,high+1n);
}
for(const src of [width,leading,trailing,gray,runs,distance(5),distance(63),
  interleave(1),interleave(8),interleave(20),interleave(31),multiply,divide(6),divide(20,1000000n)])compare(src);
// Keep the proved positive local and the tighter bound on the zero count.
const inferred=smart.find(trailing.replaceAll('0..'+max,'1..65535'));
assert(inferred.changed);
assert(fast(R.compile(inferred.source)).includes('__builtin_ctz(uint32_t('));
assert(fast(R.compile(trailing)).includes('__builtin_ctzll'));
compare(inferred.source);

let rejected=0;
function refuse(src,change=()=>{}){
  const fn=R.compile(src)[0];
  change(fn);
  const env=new Map(fn.params.map(p=>[p.name,{id:p.name,lo:p.domain[0],hi:p.domain[1]}]));
  assert.equal(fold(fn,env,()=>assert.fail('partial bit fold'),fast.lit),false,src);
  rejected++;
}
refuse(width.replace('0..','-1..'));
refuse(width.replace('acc += 1','acc += 2'));
refuse(width.replace('var acc','var extra = t + u\n    var acc'));
refuse(trailing.replace('return acc','return v'));
refuse(leading.replace('acc = 0\n        else','acc = 1\n        else'));
refuse(gray.replace('!=','=='));
refuse(runs.replace('previous = digit','previous = 0'));
refuse(distance(5).replace('rhs = rhs /','rhs = lhs /'));
refuse(interleave(32));
refuse(interleave(20).replace('stride *= 4','stride *= 3'));
refuse(multiply.replace('2147483647',String(max)));
refuse(divide(6).replace('bit = 32','bit = 31'));
refuse(divide(6).replace('1..1000000','0..1000000'));
refuse(divide(6).replace('rest -= u','rest -= t'));
refuse(width,f=>{f.service=true});
refuse(width,f=>{f.body[1].high=62n});
refuse(width,f=>{f.body[0].domain=[1n,max]});
refuse(width,f=>{f.body[2].body[0].e.wraps=true});
refuse(width,f=>{f.body[2].body[1].fit=[{k:'over',check:true}]});
refuse(gray,f=>{f.body[2].body[0].domain=[0n,100n]});
refuse(runs,f=>{f.body[3].body[0].name='previous'});

const dir=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'raptor-bitloops-'));
try{
  const bin=path.join(dir,'check');
  for(const target of [[],['-march=native']]){
    cp.execFileSync('g++',['-x','c++','-std=c++17','-O2',...target,'-fsanitize=undefined',
      '-fno-sanitize-recover=all','-o',bin,'-'],{input:cpp+checks+'}\n'});
    cp.execFileSync(bin);
  }
  console.log(kernels+' binary folds matched '+cases+' VM results per target and refused '+rejected+' near misses');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
