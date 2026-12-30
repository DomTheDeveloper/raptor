'use strict';

// Run with node tests/radix.js from the repository root. Compare native checked paths
// to the exact VM, including zero trips and both sides of chunk boundaries.
const assert=require('node:assert/strict');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const {execFileSync}=require('node:child_process');
const R=require('../certified/src/engine.js'),VM=require('../certified/src/vm.js'),fast=require('../certified/src/fast.js');

function source(base,seed,step,extra=''){
  return 'halt def reduce(number: int[0..4294967295], target: int[0..4294967295]) -> int:\n'+
    '    var rest = number\n    var total = '+seed+'\n'+
    (extra?'    var '+extra+'\n':'')+'    while rest > 0:\n'+
    step.split('\n').map(s=>'        '+s+'\n').join('')+
    '        rest = rest / '+base+'\n    return total\n';
}
const product=source(10,1,'total *= rest % 10');
const energy=source(7,0,'var unit = rest % 7\ntotal += unit * unit');
const hits=source(10,0,'if rest % 10 == wanted:\n    total += 1','wanted = target % 10');
const weighted=source(10,0,[
  'var unit = rest % 10','if odd == 1:','    unit *= 2','    if unit > 9:',
  '        unit -= 9','total += unit','odd = 1 - odd'
].join('\n'),'odd = 0');
const cases=[product,energy,hits,weighted,
  source(16,0,'var unit = rest % 16\nif unit > total:\n    total = unit'),
  source(3,0,'if rest % 3 != 2:\n    total += 4'),
  weighted.replace('odd = 0','odd = 1')];
const programs=cases.map(s=>R.compile(s));
const native=programs.map((f,i)=>{
  const cpp=fast(f,'raptor_digits'+i);
  assert.match(cpp,/radixTable/,cases[i]);
  return cpp;
});
for(const s of [
  product.replace('rest % 10','rest % 9'),
  product.replace('0..4294967295','0..4294967296'),
  product.replace('0..4294967295','-1..4294967295'),
  product.replace('total = 1','total = 2'),
  energy.replace('unit * unit','unit * total'),
  energy.replace('unit * unit','unit * number'),
  hits.replace('total += 1','total += 1\n        else:\n            total += 2'),
  weighted.replace('1 - odd','odd + 1'),
  weighted.replace('unit -= 9','total -= 9')
])assert.doesNotMatch(fast(R.compile(s)),/radixTable/,s);

// Preserve dynamic checks even if the surrounding syntactic pattern fits.
const checked=R.compile(weighted);
checked[0].body.at(-2).body[1].yes[0].e.check=true;
assert.doesNotMatch(fast(checked),/radixTable/);

const values=new Set([0,1,9,10,101,1001,90909,1000000,3000000003,4294967295]);
for(const b of [3,7,10,16])for(let p=b;p<=4294967295;p*=b)
  for(const d of [-1,0,1])values.add(p+d);
const inputs=Array.from(values).flatMap(n=>[0,1,9,4294967295].map(t=>[n,t]));
let state=17;
for(let i=0;i<512;i++){
  state=(Math.imul(1664525,state)+1013904223)>>>0;
  inputs.push([state,i%10]);
}
const cpp=native.join('\n')+'\n#include <iostream>\nint main(){\n'+
  'int64_t n,t,out;\nwhile(std::cin>>n>>t){\n'+
  programs.map((_,i)=>'if(!raptor_digits'+i+'_try(n,t,&out)) return 1;\nstd::cout << out << "\\n";').join('\n')+
  '\n}\nreturn 0;\n}\n';
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-radix-'));
try{
  const exe=path.join(dir,'check');
  execFileSync(process.env.CXX||'g++',['-O3','-std=c++17','-x','c++','-','-o',exe],{input:cpp});
  const input=inputs.map(pair=>pair.join(' ')).join('\n')+'\n';
  const results=execFileSync(exe,[],{input,encoding:'utf8'}).trim().split(/\s+/);
  assert.equal(results.length,inputs.length*programs.length);
  let at=0;
  for(const pair of inputs)programs.forEach((f,i)=>{
    const expected=VM.execute(f,pair.map(String),{});
    assert(expected.ok);
    assert.equal(results[at++],String(expected.value),cases[i]+pair.join(','));
  });
  console.log('radix reductions passed',at,'native comparisons');
}finally{
  fs.rmSync(dir,{recursive:true,force:true});
}
