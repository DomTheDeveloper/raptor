'use strict';
// Execute both sides of the polynomial shortcut through the public try ABI.
const assert=require('node:assert/strict'),cp=require('node:child_process');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const R=require('../src/engine'),VM=require('../src/vm'),fast=require('../src/fast');
const squares=`def squares(n: int[0..7]):
    total=0
    for i in range(n):
        total+=(i+1)*(i+1)
    return total`;
const mirror=`def mirror(a: int[2..4], n: int[1..7], b: int[-2..2]):
    x=a
    for i in range(n):
        x=b-x
    return x`;
const nested=`def nested(n: int[0..7]):
    total=0
    for i in range(n):
        for j in range(i):
            total+=i-j
    return total`;
const live=name=>fs.readFileSync(path.join(__dirname,'../../examples/live',name+'.rap'),'utf8')
  .replaceAll(/0\.\.\d+/g,'0..6');
const cases=[squares,squares.replace('0..7','0..0'),squares.replace('0..7','1..1'),
  mirror,mirror.replace('1..7','3..7'),mirror.replace('1..7','-2..4'),
  nested,nested.replace('0..7','2..2'),nested.replace('0..7','3..5'),
  live('panel'),live('panel').replace('cols: int[0..6]','cols: int[2..5]'),
  live('sampling'),live('trajectory')];
const cpp=['#include <cassert>','#include <iostream>'],checks=['int main(){'],rows=[];
let valid=0;
for(const [i,src] of cases.entries()){
  // Preserve the exact loop for the VM and exercise the shortcut pass
  // independently of the earlier range-sum optimization.
  const fn=R.compile(src,{optimize:false}),id='raptor_arm'+i,code=fast(fn,id),params=fn.at(-1).params;
  assert(code.includes('Polynomial jump'),src);
  if(src===squares)assert(code.includes('uint64_t(w0) <= 1'));
  if(src===nested)assert(code.includes('w0 == 2'));
  if(src===mirror){
    assert(code.includes('degree 0, period 2')&&!code.includes('pjCycles'));
    assert(code.indexOf('w1 == 1')>=0&&code.indexOf('w1 == 1')<code.indexOf('w1 <'));
  }
  cpp.push(code);
  const start=rows.length;
  // Exhaust every valid tuple, then mix invalid arguments into every arm.
  function visit(xs,inside){
    if(xs.length===params.length){
      const result=inside&&VM.execute(fn,xs);
      if(inside){assert(result.ok);valid++}
      rows.push([...xs,+inside,inside?result.value:79].join(' '));
      return;
    }
    const [lo,hi]=params[xs.length].domain;
    const values=new Set([lo-1n,hi+1n,0n,1n,2n,-(1n<<63n),(1n<<63n)-1n,(1n<<32n)+1n]);
    for(let x=lo;x<=hi;x++)values.add(x);
    for(const x of values)visit([...xs,x],inside&&lo<=x&&x<=hi);
  }
  visit([],true);
  const args=params.map((_,i)=>'x['+i+']').join(',');
  checks.push(`for(int k=0;k<${rows.length-start};++k){
    int64_t x[${params.length}],out=79,wanted;
    bool accept;
    for(auto &v:x)std::cin>>v;
    std::cin>>accept>>wanted;
    assert(std::cin&&!${id}_try(${args},nullptr));
    assert(${id}_try(${args},&out)==accept&&out==wanted);
  }`);
}
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-arms-'));
try{
  const exe=path.join(tmp,'check');
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-fsanitize=undefined',
    '-fno-sanitize-recover=all','-x','c++','-','-o',exe],{input:[...cpp,...checks,'}'].join('\n')});
  cp.execFileSync(exe,{input:rows.join('\n')+'\n'});
  console.log('PASS',valid,'VM comparisons,',rows.length-valid,'rejections,',rows.length,'null outputs (UBSan)');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
