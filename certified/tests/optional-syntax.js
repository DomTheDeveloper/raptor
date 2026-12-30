'use strict';
// Vary annotations independently, holding the accepted input set fixed.
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const R=require('../src/errors'),columns=require('../src/columns');
const read=file=>fs.readFileSync(path.join(__dirname,'../../examples',file+'.rap'),'utf8');
const original=read('columns/coordinate');
const compile=s=>columns(s,'raptor_coordinate',0);
const baseline=compile(original);
const params=['',': int',': int[0..1000000]',': int{0..1_000_000}'];
const modes=['def','halt def'];
const limit=(name,type)=>type.includes('..')?'':'    require 0 <= '+name+' <= 1_000_000\n';
let kernels=0,exits=0;
for(const mode of modes)for(const x of params)for(const y of params)
for(const result of ['',' -> int'])for(const local of ['s','var s','var s: int']){
  const src=mode+' coordinate(x'+x+', y'+y+')'+result+':\n'+limit('x',x)+limit('y',y)+
    '    '+local+' = x + y\n    return s * (s + 1) / 2 + y\n';
  if(!kernels)assert.equal(src,original);
  const check=R.check(src);
  assert.equal(check.mode,'halt',src);
  assert.equal(check.fallible,false,src);
  const unit=compile(src);
  assert.deepEqual(unit.info.intervals,baseline.info.intervals,src);
  assert.equal(unit.code,baseline.code,src);
  assert.equal(R.run(src,[3,5]).value,41n,src);
  assert.equal(R.run(src,[1000000,1000000]).value,2000002000000n,src);
  for(const args of [[-1,0],[0,-1],[1000001,0],[0,1000001]])
    assert.equal(R.run(src,args).code,'InvalidError',src);
  kernels++;
}
const divide=read('safety/divide');
for(const mode of modes)for(const a of ['a','a: int'])for(const b of ['b','b: int'])
for(const result of ['',' -> Result[int]']){
  const src=divide.replace('def divide(a, b)',mode+' divide('+a+', '+b+')'+result);
  assert.deepEqual(R.check(src).errors,['DivideByZeroError'],src);
  assert.equal(R.run(src,[12,3]).value,4n,src);
  assert.equal(R.run(src,[12,0]).code,'DivideByZeroError',src);
  const ignored=src+'\ndef use(x, y):\n    divide(x, y)\n    return 0\n';
  assert.equal(R.check(ignored).code,'DivideByZeroError',src);
  exits++;
}
// Missing annotations never grant safety facts. A real contract still matters.
assert.equal(R.check('def divide(a, b):\n    return a / b').code,'DivideByZeroError');
for(const header of ['def divide(a, b: nonzero int)','halt def divide(a: int, b: nonzero int) -> int']){
  const src=header+':\n    return a / b\n';
  assert.equal(R.run(src,[12,3]).value,4n);
  assert.equal(R.run(src,[12,0]).code,'InvalidError');
}
console.log('PASS',kernels,'identical coordinate kernels and',exits,'checked error signatures');
