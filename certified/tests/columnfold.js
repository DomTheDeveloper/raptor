'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const cp=require('node:child_process'),fold=require('../src/columnfold');
const samples=[
  [48n,i=>i%(i%3n?2n:16n)===0n?1n:0n],
  [47n,i=>{const r=i*7n%47n;return r<47n-r?r:47n-r}],
  [293n,i=>17n*i+i/3n-i/11n+i/33n],
];
const hi=200000n,v={id:'x',lo:0n,hi};
const reject=()=>assert.fail('partial emission');
const checks=samples.map(([m,fn],j)=>{
  const ys=Array.from({length:Number(m)},(_,i)=>fn(BigInt(i))),body=[];
  assert(fold(v,m,ys,s=>body.push(s)));
  assert(!fold({...v,lo:-1n},m,ys,reject));
  assert(!fold({...v,hi:1n<<32n},m,ys,reject));
  if(j===1)assert(!fold({...v,hi:4294967295n},m,ys,reject));
  if(j===2)assert(fold({...v,hi:4294967295n},m,ys,()=>{}));
  const broken=ys.slice();broken[ys.length-1]++;
  assert(!fold(v,m,broken,reject));
  return `{
    constexpr uint32_t reference[] = {${ys.join(',')}};
    for(uint32_t x=0; x<=${hi}u; ++x) {
      ${body.join('\n')}
      assert(foldResult == reference[x % ${m}u]);
    }
  }`;
});
const dir=fs.mkdtempSync(path.join(require('os').tmpdir(),'raptor-columnfold-'));
try{
  const bin=path.join(dir,'a');
  const input='#include <cassert>\n#include <cstdint>\n#include <algorithm>\nint main(){'+checks.join('\n')+'}';
  cp.execFileSync('g++',['-std=c++17','-O3','-x','c++','-','-o',bin],{input});
  cp.execFileSync(bin);
  console.log('PASS periodic column arithmetic and rejected near-matches');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
