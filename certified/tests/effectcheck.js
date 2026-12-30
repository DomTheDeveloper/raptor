'use strict';
const assert=require('node:assert/strict');
const R=require('../src/errors');
const emit=require('../src/emit');
let count=0;
function accepts(source,allowed=[],inferred=[]){
 const report=R.check(source);
 assert.ok(report.ok,source+'\n'+report.message);
 assert.deepEqual(report.effects,{allowed,inferred});
 count++;
}
function rejects(source,pattern,code='EffectsError',line){
 const r=R.check(source);
 assert.equal(r.code,code,source+'\n'+JSON.stringify(r));
 assert.match(r.message,pattern);
 if(line!==undefined)assert.equal(r.line,line);
 count++;
}
const body='def square(x):\n    return x*x';
for(const pre of ['pure ','@pure\n','@effects()\n','pure halt ']){
 const s=pre+body;
 accepts(s);
 assert.equal(R.run(s,[-7]).value,49n);
 assert.ok(emit(s).ok);
 assert.equal(emit(s).code,emit(body).code);
}
assert.equal(R.run('def pure(x):\n    return x+2',[2]).value,4n);
assert.equal(R.check(body).effects,undefined);
accepts('@effects(read, write)\n'+body,['read','write']);
accepts('pure def count(n: int{0..7}):\n    if n == 0:\n        return 0\n    return n + count(n-1)');
accepts('pure def divide(x):\n    if x == 0:\n        return error(DivideByZero)\n    return 6/x');
accepts('pure def sum_local(x):\n    xs = [x, 1]\n    xs[1] += x\n    return sum(xs)');
accepts('pure def stack_local(x):\n    list xs = []\n    append(xs, x)\n    append(xs, 5)\n    return pop(xs)');
accepts('pure def add(xs):\n    return sum(x*x for x in xs if x > 0)');
accepts('def unused(x):\n    print(x)\n    return x\n@pure\n'+body);
const io='@effects(read, write)\ndef echo() -> Result[int]:\n    x = read_byte()?\n    print(x)\n    return x';
accepts(io,['read','write'],['read','write']);
const file='@effects(read)\ndef fetch(p: text) -> Result[int]:\n    return read_int_file(p)?';
accepts(file,['read'],['read']);
assert.equal(R.run(file,['data'],{files:new Map([['data','42']])}).value,42n);
assert.equal(R.run(file,['data']).code,'FileNotFoundError');
const output=[];
assert.equal(R.run(io,[],{readByte:()=>42,writeLine:line=>{output.push(line);return true}}).value,42n);
assert.deepEqual(output,['42']);
rejects(io.replace('read, write','read'),/write.*print/,undefined,4);
rejects(io.replace('read, write','write'),/read.*read_byte/,undefined,3);

const logging=`@effects(write)
def log(x):
    print(x)
    return x

def proxy(x):
    return log(x)

pure def run(x):
    return 1 + proxy(x)
`;
rejects(logging,/run .*write.*run -> proxy .* -> log .* -> print/,undefined,10);
accepts(logging.replace('pure def','@effects(write)\ndef'),['write'],['write']);
rejects('pure def first(x):\n    return later(x)\ndef later(x):\n    print(x)\n    return x\ndef test(x):\n    return x',/first -> later .* -> print/);
rejects('pure def f():\n    return 0 if true else read_byte()',/read.*read_byte/);
rejects('pure def f(xs):\n    return sum(read_byte() for x in xs)',/read.*read_byte/);
rejects('pure def f(xs):\n    return len([read_byte() for x in xs])',/read.*read_byte/);
rejects('pure def f(x):\n    return write_int(x)',/write.*write_int/);
for(const call of ['read_file("s")','read_int_file("s")','read_int_record("s", 0)'])
 rejects('pure def f():\n    return '+call,/read.*read_/);

const logged='def log(x):\n    print(x)\n    return x\npure def f(xs):\n    return ';
rejects(logged+'xs.iter().map(log).sum()',/f -> log .* -> print/);
rejects(logged+'sum(map(log, xs))',/f -> log .* -> print/);
rejects('pure def f(xs):\n    return xs.fold(0, |a, x| a + write_int(x))',/write.*write_int/);
accepts('pure def f(xs):\n    return xs.filter(|x| x > 0).map(|x| x*x).sum()');

const bump=`def change(ys: Array(int, 2)):
    ys[0] += 1
    return ys[0]
`;
const local=bump+`pure def mine(xs: Array(int, 2)):
    tmp = xs
    v = change(tmp)
    return v + xs[0]`;
accepts(local);
assert.equal(R.run(local,[[3,4]]).value,7n);
const mutate=bump+'pure def mine(xs: Array(int, 2)):\n    return change(xs)';
rejects(mutate,/mutate.*mine -> change .* -> assignment to ys/,undefined,5);
accepts(mutate.replace('pure def','@effects(mutate)\ndef'),['mutate'],['mutate']);
rejects('pure def swap(xs: Array(int, 2)):\n    xs[1], xs[0] = xs[0], xs[1]\n    return xs[0]',/mutate.*assignment to xs/);
rejects('def mutate(xs):\n    xs[0] = 9\n    return 0\npure def f(ys):\n    return mutate(ys)',/mutate.*assignment to xs/);
for(const op of ['append(xs, 0)','clear(xs)','xs.pop()','replace(xs, 0, 2)','let x = pop(xs)'])
 rejects('pure def f(xs):\n    '+op+'\n    return 0',/mutate/);
// Recursive parameter permutations transfer the mutation back to the caller
// even though the directly mutated formal is bound to a private array.
rejects(`def flip(a: Array(int, 2), b: Array(int, 2), n):
    if n > 0:
        return flip(b, a, n-1)
    a[0] = 1
    return a[0]
pure def call(xs: Array(int, 2)):
    tmp = [0, 0]
    return flip(tmp, xs, 1)`,/call -> flip .* -> flip .* -> assignment to a/);

rejects('@effects(typo)\n'+body,/Unknown effect/);
rejects('@effects(read, read)\n'+body,/Repeated/,'DuplicateError');
rejects('@effects(read,)\n'+body,/commas/,'SyntaxError');
rejects('@effects(read write)\n'+body,/commas/,'SyntaxError');
rejects('@pure\n@pure\n'+body,/one effect/,'DuplicateError');
rejects('@pure\npure '+body,/one effect/,'DuplicateError');
rejects('@pure',/Expected a function/,'SyntaxError');
rejects('@pure\ntype Q = UInt(5)\n'+body,/runtime function/,'SyntaxError');
rejects('@pure\ndef F(t: type) -> type:\n    return t\n'+body,/runtime function/,'SyntaxError');
rejects('@other\n'+body,/Use @pure/,'SyntaxError');
console.log('PASS',count,'effect contracts, transitive calls, local mutation, recursive forwarding and identical C++');
