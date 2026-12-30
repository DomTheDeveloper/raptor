'use strict';
// Run with --native to exercise emitted code, including failed lookups.
const assert=require('node:assert/strict');
const cp=require('node:child_process'),fs=require('node:fs'),os=require('node:os'),path=require('node:path');
require('../../../certified/src/plugins').enable(['inverse']);
const R=require('../../../certified/src/errors'),emit=require('../../../certified/src/emit'),inverse=require('..');
let runs=0,rejections=0,native=0;
function reject(src,code,line=3){
 const c=R.check(src);
 assert.equal(c.code,code,src+'\n'+c.message);
 assert.equal(c.line,line,src);
 rejections++;
 return c;
}
function expect(src,arg,want,line=3){
 for(const optimize of [true,false]){
  const r=R.run(src,[arg],{optimize});
  if(want===null){
   assert.equal(r.code,'NotFoundError',src);
   assert.equal(r.line,line,src);
  }else assert.deepEqual(r,{ok:true,value:BigInt(want)},src);
  runs++;
 }
}
const inverseOf=(expr,header='def offset(x)')=>header+':\n    return '+expr+'\nframe = inverse(offset)';
const sample=fs.readFileSync(path.join(__dirname,'../examples/inverse.rap'),'utf8');
expect(sample,80,1);
expect(sample,17,null,4);
const offset=inverseOf('16 + 64 * x');
assert.deepEqual(R.check(offset).errors,['NotFoundError']);
for(const header of ['def offset(x)','pure def offset(x: int)','def offset(x) -> int','@pure\ndef offset(x: int) -> int']){
 const src=inverseOf('16 + 64*x',header);
 expect(src,-48,-1);
 expect(src,80,1);
 expect(src,17,null,header.startsWith('@')?4:3);
}
const prop='\ndef user(x) -> Result[int]:\n    return frame(x)?';
expect(offset+prop,16,0);
expect(offset+prop,-47,null);
const handled=offset+'\ndef user(x):\n    match frame(x):\n        ok(v):\n            return v\n        err(NotFound):\n            return -7';
expect(handled,17,-7);
expect(handled,144,2);
assert.equal(R.check(handled).fallible,false);
for(const use of ['return frame(y)','frame(y)\n    return 0','x = frame(y)\n    return x'])
 reject(offset+'\ndef user(y):\n    '+use,'NotFoundError',5);
for(const [expr,a,b] of [
 ['x',1n,0n],['-x + 4',-1n,4n],['3*(x-2) - x + 5',2n,-1n],
 ['-3 * (2*x + 8) - 2',-6n,-26n],['x*0x10 + 1_000',16n,1000n],
 ['(x-2)**2 - x*x',-4n,4n],['9007199254740993*x-1',9007199254740993n,-1n]
]){
 const src=inverseOf(expr);
 const partial=a!==1n&&a!==-1n;
 assert.equal(R.check(src).fallible,partial,src);
 const back=src+'\ndef back(x)'+(partial?' -> Result[int]':'')+':\n    return frame(offset(x))'+(partial?'?':'');
 for(const x of [-10000000000000000000000n,-1n,0n,1n,10000000000000000000000n]){
  expect(src,a*x+b,x);
  expect(back,x,x);
  if(partial)expect(src,a*x+b+1n,null);
 }
}
for(const expr of ['0','x-x','0*x+2','x*x','x**2','(x-2)*(x-2)','x/2','x%7']){
 const r=reject(inverseOf(expr),'NotInjectiveError');
 assert.match(r.message,/maps both/);
}
for(const expr of ['x**3','2*x*x+x','abs(x)','x/1','x % 7 + x','wrap u8(x)','clamp u8(x)','x if x>0 else 3'])
 reject(inverseOf(expr),'InverseUnknownError');
for(const header of ['def offset(x: u8)','def offset(x: int{0..10})','def offset(x: bool)','def offset(x,y)','def offset(x) -> Result[int]'])
 reject(inverseOf('x',header),'InverseUnknownError');
reject(inverseOf('x').replace('    return','    print(x)\n    return'),'InverseUnknownError',4);
reject('frame = inverse(offset)\ndef offset(x):\n    return x','InverseUnknownError',1);
reject(offset+' + 1','SyntaxError');
reject(offset+'\n    return 33','SyntaxError');
reject(offset.replace('inverse(offset)','inverse(offset,32)'),'SyntaxError');
reject(offset+'\nframe = inverse(offset)','DuplicateError',4);
reject('def inverse(x):\n    return x\n'+offset,'SyntaxError',5);
reject('from rust import u8 as inverse\n'+offset,'SyntaxError',4);
reject(inverseOf('x')+'\ndef bad():\n    return offset(true)','TypeMismatchError',5);
expect('const _inverse_value = 99\n'+offset,80,1);
expect('const _inverse_delta = 99\n'+offset,-48,-1);
expect('const NotFound = 1\n'+offset,17,null,4);
expect('def inverse(x):\n    return x+2\ndef f(y):\n    return inverse(y)',1,3);
const untouched=[{tok:['def','inverse','(','x',')',':'],line:1,indent:0}];
assert.equal(inverse.expand(untouched,{},assert.fail),untouched);
if(process.argv.includes('--native')){
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-inverse-'));
 try{
  const result=emit(offset);
  assert.ok(result.ok,result.message);
  fs.writeFileSync(path.join(dir,'check.cpp'),result.code);
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-fsanitize=undefined','-fsanitize-undefined-trap-on-error','check.cpp','-lgmpxx','-lgmp','-o','check'],{cwd:dir});
  for(const [arg,want] of [[-48,-1],[16,0],[80,1],[17,null],[-47,null]]){
   const r=cp.spawnSync(path.join(dir,'check'),[String(arg)],{encoding:'utf8'});
   assert.equal(r.status,want===null?1:0);
   assert.equal(r.stdout,want===null?'':want+'\n');
   assert.equal(r.stderr,want===null?'NotFoundError\n':'');
   native++;
  }
 }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
console.log('PASS',runs,'inverse VM cases,',rejections,'diagnostics,',native,'native cases');
