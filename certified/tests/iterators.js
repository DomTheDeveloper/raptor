'use strict';
// node certified/tests/iterators.js --native
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const path=require('node:path'),cp=require('node:child_process');
const R=require('../src/errors'),emit=require('../src/emit');
let checked=0,native=0;
const run=(source,args,want,trace=[])=>{
 const actual=[];
 const r=R.run(source,args,{writeLine:x=>{actual.push(String(x));return true}});
 assert.deepEqual(r,{ok:true,value:BigInt(want)},source+' '+r.message);
 assert.deepEqual(actual,trace.map(String),source);
 checked++;
};
const sig='def f(xs: Buffer(Int(-100,100), 128), bias: int):\n    ';
const rust=sig+'return xs.iter().filter(|x| x > 0).map(|x| x*x + bias).sum()';
const python=sig+'return sum(map(lambda x: x*x + bias, filter(lambda x: x > 0, xs)))';
const loop=sig+`var total = 0
    for x in xs:
        if x > 0:
            let square = x*x + bias
            total += square
    return total`;
const compiled=[rust,python,loop].map(source=>{
 const result=emit(source);
 assert.ok(result.ok&&result.fast,source+' '+result.message);
 return result.code;
});
function kernel(code){
 const i=code.indexOf('raptor_run_try(');
 assert.ok(i>0);const j=code.indexOf('\n}',i);assert.ok(j>i);
 return code.slice(i,j+2);
}
assert.equal(compiled[0],compiled[1]);
assert.equal(kernel(compiled[0]),kernel(compiled[2]));
assert.equal((kernel(compiled[0]).match(/for \(/g)||[]).length,1);
const samples=[[[],42],[[0],1],[[-4,2,5],-3],[[100,-100,5,2,3],19],
 [Array.from({length:128},(_,i)=>i-64),-9],[[1,2],'18446744073709551616']];
for(const args of samples){
 const want=args[0].reduce((a,x)=>x>0?a+BigInt(x*x)+BigInt(args[1]):a,0n);
 for(const src of [rust,python,loop,sig+'return sum(x*x + bias for x in xs if x > 0)'])run(src,args,want);
}
const func=expr=>'def f(xs: int[]):\n    return '+expr;
const sequence=[2,-3,0,4];
for(const [expr,expected,empty] of [
 ['xs.product()',0,1],['xs.filter(|x| x != 0).count()',3,0],
 ['xs.filter(|x| x != 0).map(|x| 20 / x).sum()',9,0],
 ['xs.iter().fold(1, |a, x| a*10 + x)',11704,1],
 ['reduce(lambda a,x: a*10 + x, xs, 1)',11704,1],
 ['xs.any(|x| x == 0)',1,0],['xs.all(lambda x: x > 0)',0,1],
 ['xs.map(|x| x > 0).all()',0,1],['any(map(lambda x: x >= 4, xs))',1,0],
 ['xs.map(|x| x if x > 0 else 1).product()',8,1]]){
 run(func(expr),[sequence],expected);run(func(expr),[[]],empty);
}
run(`def add(a,b):
    return a+b
def twice(x):
    return x*2
def f(xs):
    result = xs.map(twice).fold(3, add)
    return result`,[sequence],9);
run(`def f(x, _ri0):
    let _ri1 = 3
    a = [1, 2, 3].map(|x| x + _ri0).sum()
    b = range(6, 0, -2).fold(0, |a, b| 10*a+b)
    return a + b + x + _ri1`,[20,2],677);
run(`def map(x):
    return [x, x]
def f():
    return sum(map(5))`,[],10);
run(`def reduce(x):
    return x + 1
def f():
    return reduce(5)`,[],6);
const watch=`def see(x):
    print(x)
    return x
def positive(x):
    print(x)
    return x > 0
`;
run(watch+func('xs.any(positive)'),[sequence],1,[2]);
run(watch+func('xs.all(positive)'),[sequence],0,[2,-3]);
run(watch+func('xs.map(see).map(|x| x + x).sum()'),[sequence],6,sequence);
run(watch+func('xs.map(see).count()'),[sequence],4,sequence);
run(watch+func('xs.fold(see(3), |a, x| a + x)'),[[]],3,[3]);
run(watch+'def f():\n    return range(see(1), see(4)).fold(see(3), |a,x| a+x)',[],9,[1,4,3]);
for(const [expr,code] of [
 ['xs.iter().map(|x| x)','SyntaxError'],['xs.fold(1,|a| a)','ArityError'],
 ['xs.fold(1,|x,x| x)','DuplicateError'],['xs.any(|x| x)','TypeMismatchError'],
 ['xs.filter(|x| x).count()','TypeMismatchError'],['xs.map(|x| x == 0).sum()','TypeMismatchError'],
 ['xs.map(|x| 1 / x).sum()','DivideByZeroError'],['xs.map(|x| x).sum(1)','ArityError'],
 ['xs.iter().sum() + 1','SyntaxError'],['xs'+'.filter(|x| x>0)'.repeat(10)+'.sum()','BudgetError']]){
 const r=R.check(func(expr));assert.equal(r.code,code,expr+' '+r.message);assert.equal(r.line,2);
 checked++;
}
if(process.argv.includes('--native')){
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-iterators-'));
 try{
  for(const [i,expr] of ['xs.iter().filter(|x| x>0).map(|x| x*x + bias).sum()',
     'xs.fold(bias, |a,x| a*10+x)','xs.any(|x| x>bias)','xs.all(|x| x>bias)'].entries()){
   const result=emit(sig+'return '+expr);
   assert.ok(result.ok&&result.fast,result.message);
   fs.writeFileSync(path.join(dir,'test.cpp'),result.code);
   cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-fsanitize=undefined',
      '-fsanitize-undefined-trap-on-error','test.cpp','-lgmpxx','-lgmp','-o','check'],{cwd:dir});
   const exe=path.join(dir,'check');
   for(const [xs,n] of samples){
    const b=BigInt(n);
    const want=[xs.reduce((a,x)=>x>0?a+BigInt(x*x)+b:a,0n),
     xs.reduce((a,x)=>a*10n+BigInt(x),b),
     BigInt(xs.some(x=>x>b)),BigInt(xs.every(x=>x>b))][i];
    const actual=cp.execFileSync(exe,[JSON.stringify(xs),String(n)],{encoding:'utf8'});
    assert.equal(actual,want+'\n',expr);native++;
   }
   const bad=cp.spawnSync(exe,['[101]','3'],{encoding:'utf8'});
   assert.deepEqual([bad.status,bad.stdout,bad.stderr],[1,'','InvalidError\n']);native++;
  }
 }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
console.log('PASS',checked,'iterator checks,',native,'native checks, identical Python/Rust-style emitted source and explicit-loop word kernel');
