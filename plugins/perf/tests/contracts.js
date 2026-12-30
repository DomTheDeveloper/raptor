'use strict';
require('../../../certified/src/plugins').enable(['perf']);
// node plugins/perf/tests/contracts.js --native
const assert=require('node:assert/strict'),cp=require('node:child_process');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const R=require('../../../certified/src/errors'),emit=require('../../../certified/src/emit'),engine=require('../../../certified/src/engine');
const all=['single_pass','constant_space','no_recursion','no_division','no_alloc','no_copy'];
const decorate=(rules,body,before='')=>'from perf import '+rules.join(', ')+'\n'+before+
 rules.map(r=>'@'+r+'\n').join('')+body;
let rejected=0,accepted=0;
function bad(rule,body,before='',pattern){
 const s=decorate([rule],body,before);
 for(const options of [{},{optimize:false},{machine:false}]){
  const report=R.check(s,options);
  assert.equal(report.code,'PerformanceError',s+'\n'+JSON.stringify(report));
  assert.ok(report.message.includes('@'+rule),report.message);
  if(pattern)assert.match(report.message,pattern);
 }
 assert.equal(emit(s).ok,false,s);
 rejected++;
}
function good(rules,body,args,value,before=''){
 const s=decorate(rules,body,before);
 const c=R.check(s);
 assert.ok(c.ok,s+'\n'+c.message);
 for(const rule of rules)assert.ok(c.proofs.some(p=>p.includes(rule)));
 assert.deepEqual(R.run(s,args),{ok:true,value},s);
 assert.deepEqual(R.run(s,args,{optimize:false}),{ok:true,value},s);
 accepted++;return s;
}
const energy='pure def energy(xs: int[]):\n    return sum(x*x for x in xs if x>0)';
const guarded=good(all,energy,[[-1,0,3,4]],25n);
good(all,energy,[[]],0n);
good(all,'def f(xs: int[]):\n    return sum(map(square,xs))',[[3,-4]],25n,
 'def square(x):\n    return x*x\n');
good(all,'def f(xs: int[], n):\n    if n>0:\n        return sum(xs)\n    else:\n        return sum(x*x for x in xs)',[[3,-4],0],25n);
const scratch='def f(x):\n    ys: int[=2] = [x,2]\n    return ys[0]';
good(['constant_space','no_copy'],scratch,[7],7n);
bad('no_alloc',scratch);
const copy='def f(xs: int[]):\n    ys = xs\n    return sum(ys)';
for(const r of ['no_copy','no_alloc','constant_space','single_pass'])bad(r,copy);
bad('no_copy','def f(xs: int[=2]):\n    ys=xs\n    return ys[0]');
bad('no_copy','def f(xs: int[=1]):\n    xs[0]=4\n    return 0');
bad('constant_space','def f(xs: int[=1]):\n    xs[0]=4\n    return 0');
const recur='def fact(n):\n    if n<=1:\n        return 1\n    return n*fact(n-1)';
for(const r of ['no_recursion','constant_space','single_pass'])bad(r,recur);
bad('no_recursion','def f(x):\n    return fact(x)',recur+'\n',/f -> fact/);
bad('no_division','def f(x):\n    return half(x)','def half(x):\n    return x/2\n',/f -> half/);
bad('no_division','def f(x):\n    return x%3');
bad('no_division','def f(x):\n    if x < 0:\n        return 0\n    return x/2');
bad('single_pass','def f(xs: int[]):\n    return sum(xs)+sum(xs)');
const scan='def scan(xs: int[]):\n    return sum(xs)\n';
bad('single_pass','def f(xs: int[]):\n    return scan(xs)+scan(xs)',scan);
bad('single_pass','def f(xs: int[]):\n    return sum(x+scan(xs) for x in xs)',scan);
bad('single_pass','def f(xs: int[=1]):\n    return xs[0]');
bad('no_division','def apply(fn1: Fn, x):\n    return fn1(x)\n'+
 'def f(x):\n    return apply(half,x)','def half(x):\n    return x/2\n',/apply -> half/);
// Calling both specializations must check both, even when the first passes.
bad('no_division','def twice(f: Fn,x):\n    return f(f(x))\n'+
 'def main(x):\n    return twice(square,x) + twice(half,x)',
 'def square(x):\n    return x*x\ndef half(x):\n    return x/2\n',/twice -> half/);
const introduced=decorate(['no_division'],'def f(n):\n    return sum(i for i in range(n))');
assert.equal(R.check(introduced,{optimize:false}).ok,true);
assert.equal(R.check(introduced).code,'PerformanceError');
assert.equal(emit(introduced).ok,false);
assert.equal(R.check('def single_pass(x):\n    return x/2').ok,true);
assert.equal(R.check('@no_alloc\ndef f(x):\n    return x').code,'ImportError');
assert.equal(engine.proofTerm(guarded).models[0].body,engine.proofTerm(energy).models[0].body);
const generated=emit(guarded),plain=emit(energy);
assert.ok(generated.ok&&plain.ok);
assert.equal(generated.code,plain.code);
if(process.argv.includes('--native')){
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-perf-'));
 try{
  fs.writeFileSync(path.join(dir,'check.cpp'),generated.code);
  cp.execFileSync(process.env.CXX||'g++',['-O3','-std=c++17','-fsanitize=undefined',
   '-fsanitize-undefined-trap-on-error','check.cpp','-lgmpxx','-lgmp','-o','check'],{cwd:dir});
  for(const [input,want] of [['[]','0'],['[-1,0,3,4]','25'],['[18446744073709551616]',String(1n<<128n)]])
   assert.equal(cp.execFileSync(path.join(dir,'check'),[input],{encoding:'utf8'}),want+'\n');
 }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
console.log('PASS',accepted,'accepted,',rejected,'rejected, optimizer recheck and identical native source');
