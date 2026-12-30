'use strict';
const assert=require('node:assert/strict');
const R=require('../src/errors');
const defs=`record P:
    a: bool
object Q:
    n: int
    p: P
`;
const run=(src,args,expected)=>assert.deepEqual(R.run(defs+src,args),{ok:true,value:BigInt(expected)},src);
const reject=src=>assert.equal(R.check(defs+src).code,'TypeMismatchError',src);
const branch=e=>'def f(p: P):\n    if '+e+':\n        return 1\n    return 0';
for(const bit of [0,1]){
 for(const test of ['p.a','p.a == true','p.a != false','p.a and true'])run(branch(test),[bit],bit);
 run(branch('not p.a'),[bit],1-bit);
 run('def f(p):\n    return p.a',[bit],bit);
 run('def f(q: Q):\n    let p = q.p\n    return p.a',[5,bit],bit);
 run('def f(q: Q):\n    var copy = q\n    copy.p.a = not q.p.a\n    return copy.p.a',[5,bit],1-bit);
 run('def f(x):\n    return Q(p=P(x), n=7).p.a',[bit],bit);
 run('def get(p: P) -> bool:\n    return p.a\ndef f(p: P):\n    return 1 if get(p) else 0',[bit],bit);
 run('def f(ps: P[=1]):\n    return ps[0].a',[[bit]],bit);
 run('def f(ps: P[=1]):\n    for p in ps:\n        if p.a:\n            return 1\n    return 0',[[bit]],bit);
 run('def f(p: P):\n    return from_bits(P, packed(p)).a',[bit],bit);
}
run('def f():\n    ps: P[=1] = P(false)\n    ps[0].a = true\n    return ps[0].a',[],1);
for(const n of [-1,2])assert.equal(R.run(defs+branch('p.a'),[n]).code,'InvalidError');
for(const test of ['p.a == 1','p.a < true','p.a + 1 > 0'])reject(branch(test));
reject('def f(p: P) -> int:\n    return p.a');
reject('def f():\n    return P(1).a');
reject('def f():\n    return Q(p=P(false), n=true).n');
reject('def f(q: Q):\n    var copy = q\n    copy.p.a = 1\n    return 0');
reject('def f():\n    ps: P[=1] = P(false)\n    ps[0].a = 1\n    return 0');
console.log('PASS bool fields, nested records, constructors, arrays and flattened inputs');
