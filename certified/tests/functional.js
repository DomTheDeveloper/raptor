'use strict';
const assert=require('node:assert/strict'),cp=require('node:child_process'),fs=require('node:fs');
const os=require('node:os'),path=require('node:path');
const R=require('../src/errors'),engine=require('../src/engine'),emit=require('../src/emit');
let checks=0,native=0;
function run(src,args,want,log=[]){
 const trace=[];
 const r=R.run(src,args,{writeLine:v=>{trace.push(String(v));return true}});
 assert.deepEqual(r,{ok:true,value:BigInt(want)},src+' '+r.message);
 assert.deepEqual(trace,log.map(String));
 checks++;
}
function reject(src,code,why){
 const r=R.check(src);
 assert.equal(r.code,code,src+' '+r.message);
 if(why)assert.match(r.message,why);
 checks++;
}
const twice=`pure def twice(f: Fn, x):
    return f(f(x))
`;
const square='def square(x):\n    return x*x\n';
const main=expr=>'def main(x):\n    return '+expr;
const named=square+twice+main('twice(square, x)');
const direct=square+'def twice(x):\n    return square(square(x))\n'+main('twice(x)');
const capture=twice+main('twice(lambda y: y + x, 5)');
const partial=`def add(x,y):
    return x+y
def main(x):
    let plus = partial(add,x)
    let mul = |z| z*3
    let both = compose(plus,mul)
    return both(5)`;
const factory=`pure def by(amount) -> Fn:
    return |a| amount + a
`;
const maker=factory+twice+`pure def main(x):
    let plus = by(x)
    return twice(plus, 2)`;
const demo=fs.readFileSync(path.join(__dirname,'../../examples/functional.rap'),'utf8');
for(const x of [-123,-1,0,1,4,111,'18446744073709551617']){
 const a=BigInt(x);
 run(named,[x],a**4n);
 run(capture,[x],a*2n+5n);
 run(maker,[x],a*2n+2n);
 run(partial,[x],a+15n);
}
const code=emit(named);
assert.ok(code.ok&&code.fast);
assert.equal(code.code,emit(direct).code);
run(demo,[[-3,0,2,4],1],34);
run(demo,[[],55],0);
run(demo,[[0,1,-20],-7],36);
run(twice.replace('f: Fn','f')+main('twice(|n| n + x, 1)'),[4],9);
run(twice.replace('f: Fn','f: fn')+main('twice(|n| n + x, 1)'),[4],9);
run('type fn = int\ndef test(x: fn):\n    return x + 1',[4],5);
run('type Fn = int\n'+twice.replace('f: Fn','f: fn')+main('twice(|n| n + x, 1)'),[4],9);
run(twice+'def forward(g: Fn, k):\n    return twice(g, twice(g,k))\n'+main('forward(lambda y: y+1, x)'),[4],8);
run('def binary(f: Fn,a,b):\n    return f(a,b)\n'+main('binary(lambda p,q: p-q, x, 4)'),[15],11);
run('def binary(f: Fn,a,b):\n    return f(a,b)\n'+main('binary(|p,q| p-q, x, 4)'),[15],11);
run(twice+main('twice(|n| n + 1,x) + twice(|n| n * 2,x)'),[4],22);
run('def f(x):\n    a = x\n    let bump = |n| n + a\n    a = 99\n    return bump(1)',[4],5);
run('def f(x):\n    let g = |n| n + x\n    let h = lambda y: g(g(y))\n    return h(2)',[3],8);
run('def f(x):\n    let inc = |n| n+1\n    let alias = inc\n    return alias(x)',[41],42);
run('def f(x):\n    if x > 0:\n        let inc = |n| n+1\n        return inc(x)\n    return x',[3],4);
run('def f(_rf0):\n    let _rf1 = |n| n + _rf0\n    return _rf1(1)',[5],6);
run('def f(y: Wrap(Byte)):\n    let wrapped = |x| (y + 2) + x\n    return wrapped(3)',[254],3);
run('def f(y: Clamp(Byte)):\n    let clipped = |x| (y + 2) + x\n    return clipped(3)',[254],258);
run('def f(xs: Array(int,2)):\n    let pick = |i| xs[0]+i\n    xs[0]=20\n    return pick(5)',[[2,3]],7);
run('def repeat(f: Fn,x,n):\n    if n <= 0:\n        return x\n    return repeat(f, f(x), n-1)\n'+main('repeat(|z| z+1, x, 4)'),[4],8);
run('def main(sum):\n    return sum([1,2]) + sum',[4],7);
run('def partial(x):\n    return x+1\n'+main('partial(x)'),[4],5);
run('pure def test(x) -> int time O(1):\n    return x+1',[4],5);
const watch='def trace(x):\n    print(x)\n    return x\n';
run(watch+'def f(x):\n    let double = |a| a+a\n    return double(trace(x))',[5],10,[5]);
run(watch+'def add(x,y):\n    return x+y\ndef f(x):\n    let plus = partial(add,trace(x))\n    return plus(2)+plus(3)',[5],15,[5]);
run(watch+factory+'def f(x):\n    let plus = by(trace(x))\n    return plus(2)+plus(3)',[5],15,[5]);
reject(watch+twice+main('twice(trace,x)'),'EffectsError',/twice .*write.*trace.*print/);
reject(watch+twice+main('twice(lambda v: trace(v), x)'),'EffectsError',/write.*print/);
reject(twice+main('twice(1, x)'),'TypeMismatchError');
reject(twice+main('twice(|v| 2/v, x)'),'DivideByZeroError');
reject(twice+main('twice(lambda v,v: v*v,x)'),'SyntaxError');
reject(twice+main('twice(x)'),'ArityError');
reject(twice+main('42'),'TypeMismatchError');
reject('def test(x):\n    let add = |v| x+v\n    return add(2,3)','ArityError');
reject('def test(x):\n    let add = |v| x+v\n    return add','TypeMismatchError');
reject('def test(x):\n    let bad = |n| n/0\n    return x','DivideByZeroError');
reject('def test(x):\n    if x>0:\n        let inc = |v| v+1\n        return inc(x)\n    return inc(x)','NameError');
reject('pure def apply(f: Fn,x) time O(1):\n    return f(x)\ndef linear(n):\n    a = 0\n    for i in range(n):\n        a += i\n    return a\n'+main('apply(linear,x)'),'TimeBoundError');
assert.deepEqual(R.check(demo).effects,{allowed:[],inferred:[]});
const cached=engine.compile(square+twice+main('twice(square,x) + twice(square,x)'));
assert.equal(cached.filter(f=>f.sourceName==='twice').length,1);
if(process.argv.includes('--native')){
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-function-'));
 try{
  for(const [source,cases] of [
   [named,[[10],[-10],[100000],['18446744073709551617']]],
   [maker,[[0],[2],[-4],['18446744073709551617']]],
   [partial,[[0],[-4],['18446744073709551617']]],
   [demo,[[[-3,0,2,4],1],[[],7],[[1,-1],-5],[[1,2,3],'18446744073709551617']]]]){
   const r=emit(source);assert.ok(r.ok&&r.fast,r.message);
   fs.writeFileSync(path.join(dir,'test.cpp'),r.code);
   cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-fsanitize=undefined',
     '-fsanitize-undefined-trap-on-error','test.cpp','-lgmpxx','-lgmp','-o','check'],{cwd:dir});
   for(const args of cases){
    const expected=R.run(source,args);
    assert.ok(expected.ok);
    const actual=cp.execFileSync(path.join(dir,'check'),args.map(x=>Array.isArray(x)?JSON.stringify(x):String(x)),{encoding:'utf8'});
    assert.equal(actual,expected.value+'\n');native++;
   }
  }
 }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
console.log('PASS',checks,'functional checks,',native,'native checks and identical C++ for named specialization');
