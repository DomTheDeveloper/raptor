'use strict';
// Run with --native to check the executable as well as the reference VM.
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const path=require('node:path'),cp=require('node:child_process');
const E=require('../src/engine'),emit=require('../src/emit');
let rejected=0,accepted=0,native=0;
function reject(source,code='TypeMismatch'){
 for(const options of [{},{optimize:false}]){
  const r=E.check(source,options);
  assert.equal(r.code,code,source+'\n'+(r.message||'unexpected acceptance'));
 }
 rejected++;
}
function run(source,args,want,log=[]){
 for(const optimize of [true,false]){
  const trace=[];
  const got=E.run(source,args,{optimize,writeLine:x=>{trace.push(String(x));return true}});
  assert.deepEqual(got,{ok:true,value:BigInt(want)},source);
  assert.deepEqual(trace,log,source);
 }
 accepted++;
}
const f=body=>'def f():\n    '+body.replaceAll('\n','\n    ');
const choose='def choose(b: bool) -> int:\n    return 2 if b else 0\n';
for(const arg of ['0','1','10-9'])reject(choose+f('return choose('+arg+')'));
reject(choose+'def f(z: int{0..1}):\n    return choose(z)');
reject(choose+f('let x = 1\nreturn choose(x)'));
run(choose+f('return choose(2 == 2)'),[],2);
run(choose+f('return choose(false)'),[],0);
const bools='def flags() -> bool[=2]:\n    return [true,false]\n';
const list=bools.replace('[=2]','[2]');
const intArray='def values() -> int[=2]:\n    return [1,0]\n';
for(const shape of ['[=2]','[2]','[]']){
 const use='def use(xs: int'+shape+'):\n    return sum(xs)\n';
 const flag='def use(xs: bool'+shape+'):\n    return len(xs)\n';
 reject(use+'def f(xs: bool[=2]):\n    return use(xs)');
 reject(flag+'def f(xs: int{0..1}[=2]):\n    return use(xs)');
 reject(flag+f('return use([1,0])'));
 reject(use+f('return use([true,false])'));
 reject(f('xs: int'+shape+' = [true,false]\nreturn 0'));
 reject(f('xs: bool'+shape+' = [1,0]\nreturn 0'));
 reject(bools+f('xs: int'+shape+' = flags()\nreturn 0'));
 reject(list+f('xs: int'+shape+' = flags()\nreturn 0'));
 reject(intArray+f('xs: bool'+shape+' = values()\nreturn 0'));
 run(flag+f('return use([true,false])'),[],2);
 run(f('xs: bool'+shape+' = [true,false]\nreturn xs[0]'),[],1);
}
for(const body of [
 'xs = [true,false]\nreturn sum(xs)',
 'xs = [true,false]\nys: int[=2] = xs\nreturn 0',
 'xs = [true,false]\nys: int[=2] = [1,2]\nys = xs\nreturn ys[0]+4',
 'xs = [true,false]\nif true:\n    xs = [0,1]\nreturn 0',
 'xs = [0,1]\nxs[0],xs[1] = true,false\nreturn 0',
 'xs: int[] = [true for i in range(2)]\nreturn 0',
 'xs: int[=2] = [1,2]\nreturn xs[true]',
 'xs = 1\nreturn xs[0]',
 'x = 1 if true else false\nreturn x',
 'x = true\nif false:\n    x=1\nreturn x'
])reject(f(body));
reject('def convert(xs: bool[=2]) -> int[=2]:\n    return xs\ndef f(xs: bool[=2]):\n    return convert(xs)[0]+2');
reject(list+f('xs: int[] = []\nxs=flags()\nreturn 0'));
reject(list+'def use(xs: int[2]):\n    return len(xs)\n'+f('return use(flags())'));
const first='def first(xs):\n    require len(xs)>0\n    return xs[0]\n';
reject(first+f('return first([true,false])+1'));
run(first+f('return first([true,false])'),[],1);
run(bools+f('return flags()[1]'),[],0);
run(f('xs: bool[=1][=2] = false\nxs[0][1]=true\nreturn xs[0][1]'),[],1);
run(f('xs = [1,0]\nxs[0],xs[1] = xs[1],xs[0]\nreturn xs[0]'),[],0);
reject(f('return (1/0)**0'),'DivideByZero');
reject(f('return missing**0'),'Name');
reject(f('xs: int[=1] = [3]\nreturn xs[1]**0'),'OutOfBounds');
reject(f('xs: int[=1] = [3]\nreturn xs**0'));
reject(f('grid: int[=1][=2] = 0\nreturn len(grid, 1/0)'),'Arity');
run(f('grid: int[=1][=2] = 0\nreturn len(grid)'),[],1);
for(const name of ['abs','sum']){
 const trace='def '+name+'(v):\n    print(v)\n    return v\n';
 run(trace+f('return '+name+'(7)**0'),[],1,['7']);
}
if(process.argv.includes('--native')){
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-types-'));
 try{
  const src=choose+'def f(flags: bool[=2]):\n    return choose(flags[0]) + choose(flags[1])';
  const r=emit(src);assert.ok(r.ok&&r.fast,r.message);
  fs.writeFileSync(path.join(dir,'test.cpp'),r.code);
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-fsanitize=undefined','-fsanitize-undefined-trap-on-error','test.cpp','-lgmpxx','-lgmp','-o','check'],{cwd:dir});
  for(const a of [0,1])for(const b of [0,1]){
   const xs=[a,b],want=2*(a+b);
   run(src,[xs],want);
   assert.equal(cp.execFileSync(path.join(dir,'check'),[JSON.stringify(xs)],{encoding:'utf8'}),want+'\n');
   native++;
  }
 }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
console.log('PASS',rejected,'source rejections,',accepted,'VM cases with and without optimization,',native,'native cases');
