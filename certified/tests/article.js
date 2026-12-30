'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),r=require('../src/errors.js');
const read=(name,dir='../../examples')=>fs.readFileSync(path.join(__dirname,dir,name+'.rap'),'utf8');
const cases=[
 ['divide','DivideByZeroError',[84,2],'42'],
 ['scan','OutOfBoundsError',[[40,1,1]],'42'],
 ['factorial','UnboundedError',[5],'120'],
 ['boxes','CounterexampleError',[13],'2'],
 ['amount','FileNotFoundError',['file'],'42'],
 ['settle','DeadlockError',[40],'42']
];
for(const [name,expected,args,want] of cases){
  const bad=r.check(read(name,'../rejected')),ok=read(name);
  assert.equal(bad.code,expected); assert.equal(r.check(ok).ok,true);
  const got=r.run(ok,args,{files:new Map([['file','21']])});
  assert.equal(got.ok,true);assert.equal(String(got.value),want);
  console.log(name,bad.code,'line',bad.line,'repaired output',want);
}
const lines=[];
const fizz=r.run(read('Fizz'),[15],{writeLine:s=>lines.push(String(s))});
assert.equal(fizz.ok,true);
assert.equal(lines.join(','),'1,2,Fizz,4,Buzz,Fizz,7,8,Fizz,Buzz,11,Fizz,13,14,FizzBuzz');
assert.equal(r.run(read('channel'),[-257]).value,255n);
for (const [file,expected] of [['0','0'],['56a','NumberFormatError'],[null,'FileNotFoundError']]){
 const v=r.run(read('amount'),['file'],{files:new Map(file===null?[]:[['file',file]])});
 assert.equal(v.ok?String(v.value):v.code,expected);
}
for(const name of ['open','forever']) {
 const x=r.run(read(name),[-1],{fuel:100,writeLine:()=>true});
 assert.equal(x.code,'FuelExhaustedError');
}
console.log('PASS repairs, FizzBuzz, signed channel, file outcomes and finite host budgets.');
assert.equal(r.check(read('wrap','../rejected')).code,'NoModulusError');
for (const [name,cases] of [
 ['clip',[[-1,0],[300,255],[10n**300n,255]]],
 ['channel',[[-1,255],[300,44],[10n**300n,0]]],
 ['tick',[[59,0],[60,1],[-2,59]]]
]) for(const [arg,expected] of cases)assert.equal(r.run(read(name),[arg]).value,BigInt(expected));
const alt=[];
assert.equal(r.run(read('Fizz').replace('i <= n','i < n'),[15],{writeLine:s=>alt.push(String(s))}).ok,true);
assert.deepEqual(alt,lines.slice(0,14));
console.log('PASS explicit cycles, saturation, large integers and a safe but wrong FizzBuzz edit.');
