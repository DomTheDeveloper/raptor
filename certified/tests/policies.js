'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const R=require('../src/errors'),E=require('../src/engine'),emit=require('../src/emit'),VM=require('../src/vm');
const demo=fs.readFileSync(path.join(__dirname,'../../examples/policies.rap'),'utf8');
const prelude=fs.readFileSync(path.join(__dirname,'../src/policies.rap'),'utf8');
let runs=0,errors=0;
function value(s,args,want){
 const r=R.run(s,args);
 assert.equal(r.ok,true,s+'\n'+r.message);
 assert.equal(r.value,BigInt(want),s);
 runs++;
}
function bad(s,code,line){
 const r=R.check(s);
 assert.equal(r.code,code+'Error',s+'\n'+r.message);
 if(line)assert.equal(r.line,line);
 errors++;
}
const body='\ndef f(x: u8, y: u8) -> Custom(u8):\n    return x + y';
const reset='policy Custom(x, lo, hi) = lo';
const middle='policy Custom(x, lo, hi) = lo + (hi-lo)/2';
const project='def f(x: int) -> Custom(Int(-10, 12)):\n    return x';
for(const [args,out] of [[[250,10],[4,255,0,127,250]],[[10,20],[30,30,30,30,30]],[[255,255],[254,255,0,127,0]]]){
 const lines=[],r=R.run(demo,args,{writeLine:x=>{if(/^[0-9]+$/.test(String(x)))lines.push(Number(x));return true}});
 assert.ok(r.ok,r.message);lines.push(Number(r.value));assert.deepEqual(lines,out);
}
assert.deepEqual(E.compile(demo).map(f=>f.name),['reflected','reset','middle','capped','cycle','demo']);

// Every standard declaration parses with an ordinary user-chosen name.
// Compare against the original primitive spelling, including signed bounds.
for(const [name,expression] of [['Fit','x / 2'],['Unlim','x + 5'],['Wrap','x + 5'],['Clamp','x + 5']]){
 const decl=prelude.split('\n').find(s=>s.startsWith('policy '+name+'(')).replace(name,'Custom');
 const example=t=>'\ndef f(x: i8) -> '+t+':\n    return '+expression;
 const direct=example(name.toLowerCase()+' i8'),source=decl+example('Custom(i8)');
 const candidate=emit(source),reference=emit(direct);
 assert.ok(candidate.ok&&reference.ok,candidate.message||reference.message);
 assert.equal(candidate.code,reference.code,name);
 const typed=E.compile(source),normal=E.compile(direct);
 for(let i=-128;i<=127;i++){
  const actual=VM.execute(typed,[i]),expected=VM.execute(normal,[i]);
  assert.ok(actual.ok&&expected.ok);assert.equal(actual.value,expected.value);runs++;
 }
}
value(reset+body,[250,10],0);
value(middle+body,[250,10],127);
value(reset+body,[250,10],0);
value(reset+'\n'+project,[100],-10);
value(middle+'\n'+project,[-100],1);
value('policy Custom(n, a, b):\n    return b if n < a else a\n'+project,[-100],12);
value('policy Custom(n, a, b) = a if n < a or n > b else n\n'+project,[2],2);
value('const Black = 7\npolicy Custom(n, a, b) = Black'+body,[200,200],7);
value(reset+'\ntype Channel(P) = P(u8)\ntype Pixel = Channel(Custom)\ndef f(xs: Array(Pixel, 2)):\n    return xs[0] + xs[1]',[[240,22]],0);
value(reset+'\ndef apply(P: type, T: type) -> type:\n    return P(T)\ntype Byte = apply(Custom, u8)\ndef f(x: Byte):\n    return (x+10)/2',[250],0);
value(reset+'\ndef f(x: u8) -> Custom(u8):\n    return (x+10)/2',[250],130);
value(reset+'\ndef f(x: Custom(u8)):\n    return (x+10)+10',[250],10);
value(reset+'\ndef f(x: u8):\n    a: Custom(u8) = x + 10\n    return a + 1',[250],1);
value(reset+'\ndef f(x: u8):\n    a: Array(Custom(u8), 2) = [x+10, 1]\n    return a[0]',[250],0);
value(reset+'\ndef helper(x: Custom(u8)):\n    return x\ndef f(x: u8):\n    return helper(x + 10)',[250],0);
value(reset+'\ndef f(x: Custom(u8), y: int):\n    return x + y',[250,10],260);
value(reset+'\ndef f(x: Custom(u8)):\n    return x + 10',[250],0);
value(reset+'\ndef f(x: Custom(u8)):\n    return x + 10',[245],255);
assert.equal(R.run(reset+body,[256,0]).code,'InvalidError');
assert.equal(R.certify(reset+'\ndef f(x: Custom(u8)):\n    return x+10',{scalar:true}).code,'ArithmeticPolicyError');
const stub='\ndef demo():\n    return 0';
bad(reset+'\n'+middle+stub,'Duplicate',2);
bad(reset+'\ntype Custom = int'+stub,'Duplicate',2);
bad('policy Wrap(x,lo,hi) = lo'+stub,'Duplicate',1);
bad('policy Custom(x,x,hi) = x'+stub,'Duplicate',1);
bad('policy Custom(x,lo) = lo'+stub,'Syntax',1);
bad('policy Custom(x,lo,hi) = secret'+stub,'Policy',1);
bad('policy Custom(x,lo,hi) = pop(x)'+stub,'Policy',1);
bad('policy Custom(x,lo,hi) = Custom(x)'+stub,'Policy',1);
bad('policy Custom(x,lo,hi) = x > hi'+stub,'Policy',1);
bad('policy Custom(x,lo,hi) = hi + 1'+body,'Range',3);
bad('policy Custom(x,lo,hi) = lo / 0'+body,'DivideByZero',3);
bad('policy Custom(x,lo,hi):\n    return lo\n    return hi'+stub,'Syntax',3);
bad(reset+'\ntype Bad = Custom(int)'+stub,'TypeMismatch',2);
bad(reset+'\ntype Bad = Custom(Clamp(u8))'+stub,'TypeMismatch',2);
bad(reset+'\ntype Bad = Custom(Array(u8, 2))'+stub,'TypeMismatch',2);
bad(stub+'\n'+reset,'Syntax',4);
bad(body,'Syntax',2);
console.log('PASS',runs,'integer and policy cases,',errors,'diagnostics, 4 prelude equivalences');
