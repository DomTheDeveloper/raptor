'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const R=require('../src/errors.js'),E=require('../src/engine.js'),VM=require('../src/vm.js');
const example=name=>fs.readFileSync(path.join(__dirname,'..','examples','vector-'+name+'.rap'),'utf8');
const program=(body)=>'def demo(n: int) -> int:\n    '+body.split(';').join('\n    ');
let count=0,refusals=0;
const reject=(source,tag)=>{
 const c=R.check(source);
 assert.equal(c.code,tag+'Error',source+' '+JSON.stringify(c));refusals++;
};
function oracle(src){
 const c=R.check(src);assert.ok(c.ok,JSON.stringify(c));
 const ast=E.compile(src);
 return (arg,expected)=>{
  const r=VM.execute(ast,[arg]);
  assert.equal(r.ok,true,r.message);assert.equal(r.value,BigInt(expected),src);
  count++;
 };
}
const positive=oracle(example('filter'));
for(let size=0;size<=8;size++){
 for(let k=0;k<3**size;k++){
  const xs=Array.from({length:size},(_,i)=>[-5,0,9][Math.floor(k/3**i)%3]);
  positive(xs,xs.reduce((a,x)=>a+Math.max(x,0),0));
 }
}
positive([10n**300n,-17n,10n**399n],10n**300n+10n**399n);
const p=oracle(example('pipeline')),series=oracle(example('series')),idx=oracle(example('index'));
for(let n=0;n<=100;n++){p(n,n<=10?n*3:2*n+2);series(n,2*n+10)}
for(let i=0;i<4;i++)idx(i,30*(i+1));
const info=E.compile(example('pipeline'))[0].vectors;
assert.deepEqual(info.lists.map(a=>a.capacity),[2,2]);
assert.equal(info.peak,4);assert.equal(info.lengthCounters,2);
assert.equal(E.compile(example('filter'))[0].vectors.peak,8);
const copy=oracle(program('list xs = [n];list copy = xs;clear(xs);append(xs, n * 3);return copy[0] + xs[0]'));
const last=oracle(program('list xs = [n];if n > 5:;    append(xs, n + 10);return xs[len(xs) - 1]'));
const checked=oracle(program('list xs = [];if n > 1:;    append(xs, n + 10);if len(xs) > 0:;    return xs[0];return n'));
const reuse=program('list xs = [];for i in range(1025):;    append(xs, n);    pop(xs);return len(xs)');
assert.equal(E.compile(reuse)[0].vectors.peak,1);oracle(reuse)(31,0);
for(let n=-99;n<100;n++){copy(n,4*n);last(n,n>5?n+10:n);checked(n,n>1?n+10:n)}
const fold=oracle(program('list xs = [n];for i in range(1, 9):;    append(xs, xs[i - 1] + 3);int total = 0;for item in xs:;    total += item;return total / len(xs)'));
for(let n=-15;n<=19;n++)fold(n,n+12);
const snapshot=oracle(program('list xs = [n, n + 1, n + 2];snapshot previous = xs;for item in previous:;    append(xs, item * 4);return xs[5] - previous[2]'));
snapshot(40,126);
const nested=oracle(program('list xs = [];for i in range(4):;    for j in range(3):;        append(xs, n + i + j);return xs[11]'));
nested(31,36);
reject(example('empty'),'Empty');
for(const [body,tag] of [
 ['list xs = [];pop(xs);return n','Empty'],
 ['list xs = [];return xs[0]','OutOfBounds'],
 ['list xs = [1];return xs[1]','OutOfBounds'],
 ['list xs = [1];return xs[-2]','OutOfBounds'],
 ['list xs = [1];return xs[n]','OutOfBounds'],
 ['list xs = [n];clear(xs);return xs[0]','OutOfBounds'],
 ['list xs = [n];pop(xs);return xs[len(xs) - 1]','OutOfBounds'],
 ['list xs = [n];if n > 0:;    clear(xs);return xs[0]','OutOfBounds'],
 ['list xs = [n];if n > 0:;    append(xs, n);return xs[1]','OutOfBounds'],
 ['list xs = [n];replace(xs, 10, n);return n','OutOfBounds'],
 ['list xs = [1];snapshot old = xs;pop(old);return n','Immutable'],
 ['list xs = [1];snapshot old = xs;replace(old, 0, 2);return n','Immutable'],
 ['list xs = [n];for item in xs:;    append(xs, item);return n','Immutable'],
 ['list xs: int[1024] = [];for i in range(1025):;    append(xs, i);return n','Capacity'],
 ['list xs = [1];return xs','Escape'],
 ['list xs = [];list xs = [];return n','Duplicate'],
 ['list n = [];return n','Duplicate'],
 ['append(xs, n);list xs = [];return n','Name'],
 ['list xs = [n];while n > 0:;    append(xs, n);return n','Capacity']
])reject(program(body),tag);
console.log('PASS '+count+' list results, '+refusals+' static refusals, snapshots, slot reuse and conditional occupancy.');
if(process.argv.includes('--native')){
 const A=require('../src/artifact'),S=require('../src/static'),emit=require('../src/emit');
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-list-'));
 const proc=require('node:child_process').execFileSync;
 const run=(bin,arg)=>proc(bin,[String(arg)],{encoding:'utf8'}).trim();
 try{
  const asm=path.join(dir,'pipe'),res=A.artifact(path.join(__dirname,'..','examples','vector-pipeline.rap'),asm,{},{});
  assert.equal(res.memory.heapBytes,0);
  for(let n=0;n<=100;n++)assert.equal(run(asm,n),String(n<=10?n*3:2*n+2));
  const code=S(example('series'));assert.ok(code.ok,code.message);assert.equal(code.report.heapBytes,0);
  const src=path.join(dir,'series.c'),bin=path.join(dir,'series');
  fs.writeFileSync(src,code.code+'\nint main(void){for(int n=0;n<=100;++n){raptor_static_result x=raptor_static(n);if(!x.ok||x.value!=2*n+10)return 1;}return 0;}\n');
  proc('gcc',['-O2','-std=c11','-fsanitize=undefined','-fno-sanitize-recover=all',src,'-o',bin]);proc(bin,[]);
  const native=emit(example('filter'));assert.ok(native.ok,native.message);
  const cpp=path.join(dir,'filter.cpp'),exe=path.join(dir,'filter');
  fs.writeFileSync(cpp,native.code);
  proc('g++',['-O3','-std=c++17',cpp,'-lgmpxx','-lgmp','-o',exe]);
  for(const xs of [[4,0,-7],[],[-5,8,9,12,9,13,10,5],[10n**500n,1,-7]]){
   assert.equal(run(exe,'['+xs.join(',')+']'),String(xs.reduce((a,x)=>x>0?a+BigInt(x):a,0n)));
  }
  console.log('PASS 101 direct x86-64 results, 101 C11 UBSan results, 4 GMP filter calls including a 501-digit positive input.');
 }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
