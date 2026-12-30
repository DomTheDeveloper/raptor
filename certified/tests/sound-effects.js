'use strict';
const assert=require('node:assert/strict');
const R=require('../src/errors');
const emit=require('../src/emit');
let count=0;
function rejects(source,code='ArityError',pattern){
 const report=R.check(source);
 assert.equal(report.code,code,source+'\n'+report.message);
 if(pattern)assert.match(report.message,pattern);
 assert.equal(emit(source).ok,false,source);
 count++;
}
function accepts(source,args,value,effects){
 const report=R.check(source);
 assert.ok(report.ok,source+'\n'+report.message);
 assert.deepEqual(report.effects,effects===undefined?undefined:{allowed:effects,inferred:effects});
 assert.deepEqual(R.run(source,args),{ok:true,value});
 assert.ok(emit(source).ok,source);
 count++;
}

// A call used to be able to supply the compiler's private write destination.
// Even @effects(mutate) doesn't extend the source signature.
for(const prefix of ['','pure ','@effects(mutate)\n']){
 rejects(`def make() -> int[1]:
    return [42]
${prefix}def main(xs: int[=1]):
    make(xs)
    return xs[0]`);
 for(const ret of ['',' -> int[1]']){
  rejects(`def make(x)${ret}:
    return [x]
${prefix}def main(xs: int[=1]):
    let size = make(42, xs)
    return size + xs[0]`);
 }
 // Compiler-generated forwarding can still write to its own destination.
 accepts(`${prefix}def make(x) -> int[1]:
    return [x]
def relay(x) -> int[1]:
    return make(x + 1)
pure def main(x):
    xs = relay(x)
    return sum(xs)`,[9],10n,[]);
}
rejects(`def make() -> int[=33]:
    return [x for x in range(33)]
def main(xs: int[=33]):
    make(xs)
    return xs[0]`);
rejects(`def make() -> bool[1]:
    return [true]
def main(xs: bool[=1]):
    make(xs)
    return 1 if xs[0] else 0`);
rejects(`def make(x) -> int[1]:
    return [x]
def main():
    xs = make()
    return sum(xs)`);
accepts(`def make(x):
    return [x]
def main(x):
    xs = make(x)
    return sum(xs)`,[5],5n);
const recursive=`pure def make(n: int{0..1}) -> int[1]:
    if n == 0:
        return [42]
    return make(n-1)
pure def main():
    xs = make(1)
    return sum(xs)`;
accepts(recursive,[],42n,[]);
rejects(recursive.replace('return make(n-1)','xs = [0]\n    make(n-1, xs)\n    return xs'));
rejects(`def make(x) -> int[1]:
    return [x]
pure def main(xs: int[=1]):
    let alias = partial(make, 1)
    return alias(xs)`);

const apply=`def apply(f: fn, x):
    return f(x)
`;
rejects(`def make(x) -> int[1]:
    return [x]
${apply}pure def main(xs: int[=1]):
    return apply(lambda n: make(n, xs), 0)`);
const captured=`def update(xs: int[=1]):
    xs[0] += 1
    return xs[0]
${apply}pure def main(xs: int[=1]):
    return apply(lambda n: update(xs), 0)`;
rejects(captured,'EffectsError',/mutate.*apply.*lambda.*update.*assignment to xs/);
accepts(captured.replace('pure def','@effects(mutate)\ndef'),[[7]],8n,['mutate']);

// Record flattening also introduces internal arguments.
const point=`object Point:
    x: int
    y: int
`;
rejects(point+`def pick(p: Point):
    return p.x
pure def main(a, b):
    return pick(a, b)`);
const records=point+`def change(ps: Point[=1]):
    ps[0].x = 42
    return ps[0].x
def main(ps: Point[=1]):
    return change(ps)`;
rejects(records.replace('def main','pure def main'),'EffectsError',/mutate.*change.*assignment to ps/);
rejects(records.replace('main(ps: Point[=1])','main(a: int[=1], b: int[=1])').replace('return change(ps)','return change(a, b)'));
accepts(records.replace('def main','@effects(mutate)\ndef main'),[[1],[2]],42n,['mutate']);
console.log('PASS',count,'effect and source arity checks for arrays, forwarding, closures and records');
