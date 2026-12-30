'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const R=require('../src/errors'),engine=require('../src/engine'),emit=require('../src/emit');
const example=fs.readFileSync(path.join(__dirname,'../../examples/types.rap'),'utf8');
const stub='\ndef demo():\n    return 1\n';
let accepted=0,rejected=0,equivalent=0;
function run(source,args,n){
 const result=R.run(source,args);
 assert.equal(result.ok,true,source+'\n'+result.message);
 assert.equal(result.value,BigInt(n),source);
 accepted++;
}
function reject(source,code,line){
 const result=R.check(source);
 assert.equal(result.code,code+'Error',source+'\n'+result.message);
 if(line)assert.equal(result.line,line,source);
 rejected++;
}
function same(named,plain){
 const a=emit(named),b=emit(plain);
 assert.ok(a.ok,a.message);assert.ok(b.ok,b.message);
 assert.ok(a.fast&&b.fast);
 assert.equal(a.code,b.code,named);
 equivalent++;
}

run(example,[[20,40]],30);
assert.equal(R.run(example,[[20]]).code,'InvalidError');
assert.equal(R.certify(example).requirements[0].type,'stereo');
assert.deepEqual(engine.compile(example).map(f=>f.name),['mix']);
same(example,'\n'.repeat(7)+'def mix(frame: u8[=2]):\n    return (frame[0] + frame[1]) / 2\n');

// Constructors can be passed, returned unmodified, partially bound and reused.
const defs=[
 'def specialize(make: type, T: type) -> type:',
 '    return make(T)',
 'type Keep(F) = F',
 'type Bytes = specialize(Keep(Buffer), u8)',
 'type Packet = Bytes(1024)',
 'type Stereo = specialize(Array, u8)(2)'
].join('\n')+'\n';
run(defs+'def f(p: Packet, x: Stereo):\n    return sum(p) + x[1]',[[1,2],[4,5]],8);
run(defs+'def f(p: Bytes(2), q: Bytes(3)):\n    return len(p) + len(q)',[[1,2],[3,4,5]],5);
run('type Compose(F,G,T) = F(G(T))\ntype Pair(T) = Array(T,2)\ntype Grid = Compose(Pair, Pair, int)\n'+
 'def f(g: Grid):\n    return g[1][0]',[[1,2,3,4]],3);
run('const width = 3\ndef row(T: type, n: int) -> type:\n    return Array(T, n + 1)\n'+
 'type R = row(int, width)\ndef last(v: R):\n    return v[3]',[[1,2,3,4]],4);
run('type Ints = Array(int)\ntype Pair = Ints(2)\ndef make(a,b) -> Pair:\n    return [a,b]\n'+
 'def f():\n    return make(1,2)[1]',[],2);
run('type Letter = u8\ntype Letters = Buffer(Letter, 2)\ndef f():\n    list xs: Letters = []\n'+
 '    xs.append(65)\n    return xs[0]',[],65);
run('type R = Int(-10,10)\nconst k: R = -5\ndef f(x: R):\n    return x + k',[8],3);
run('type Exact = num\nconst third: Exact = 1 / 3\ndef f():\n    return exact(third * 3)',[],1);
run('type Hour = int{1..12}\nrecord Time:\n    hour: Hour\ntype Meeting = Time\n'+
 'def f(t: Meeting) -> Wrap(Hour):\n    return t.hour + 1',[12],1);
run('type Hour = Int(1,12)\ndef f(x: Hour) -> wrap Hour:\n    return x + 1',[12],1);
run('type Byte = u8\ntype Limit = Clamp(Byte)\ndef f(x: Byte) -> Limit:\n    return x + 1',[255],255);
run('type Z = int\ndef f(x: nonzero Z):\n    return 10 / x',[2],5);
const checked='type Byte = u8\ntype Checked = Result(Byte)\ndef next(x: Byte) -> Checked:\n    return x + 1\n'+
 'def demo(x: Byte):\n    match next(x):\n        ok(value: Byte):\n            return value\n        err(Overflow):\n            return 0';
run(checked,[255],0);run(checked,[254],255);
run(checked.replace('-> Checked','-> Result[Byte]'),[3],4);

// The type namespace does not rewrite runtime calls, variables, comments or strings.
run('type Pair(T) = Array(T, 2)\ndef Pair(x):\n    return x + 1\n'+
 'def f(frame: Pair(u8)):\n    return Pair(frame[1])',[[9,11]],12);
run('type Count = int\ndef f(Count: Count):\n    return Count # int[<=4]',[7],7);
run('type Byte = u8\ndef f():\n    return len("Byte[<=4]")',[],9);
run('record Array:\n    n: int\ntype Alias = Array\ndef f(x: Alias):\n    return x.n',[3],3);
run('type Byte = u8\ndef f(x: Byte):\n    return x',[255],255);
assert.equal(R.run('type Byte = Int(0, 1)\ndef f(x: Byte):\n    return x',[255]).code,'InvalidError');
reject('def f(x: UndeclaredByte):\n    return x','Syntax',1);

for(const [bad,code] of [
 ['type X = Missing','UnknownType'],['type X = X','UnknownType'],['type A = B\ntype B = A','UnknownType'],
 ['type X = u8\ntype X = int','Duplicate'],['type X = u8\nconst X = 1','Duplicate'],
 ['type Pair(T,T) = T','Duplicate'],['type A = u8\nrecord A:\n    n: int','Duplicate'],
 ['type F = Array(u8, 1, 2)','Arity'],['type A = int(1)','TypeMismatch'],['type A = 42','TypeMismatch'],
 ['type A(T) = Array(1, T)','TypeMismatch'],['type A = Array(u8, int)','TypeMismatch'],
 ['type A = Int(5, -5)','Range'],['type A = Buffer(u8, 0)','Budget'],
 ['type A = Array(Array(int, 1001), 1000)','Budget'],['type A = Array(Buffer(u8, 1), 2)','TypeMismatch'],
 ['type A = Array(Array(Array(int, 1), 2), 3)','TypeMismatch'],['type A = Wrap(int)','TypeMismatch'],
 ['type A = Result(Array(u8, 2))','TypeMismatch'],['type A = Array(u8, 4 / 0)','DivideByZero'],
 ['type A = Array(u8, 4) extra','Syntax'],['type A = u8, extra: int','Syntax'],
 ['type Apply(F, T) = F(T)\ntype Y = Apply(u8, int)','TypeMismatch'],
 ['type Loop(F) = F(F)\ntype Bad = Loop(Loop)','Budget'],
 ['def f(n: int) -> type:\n    return n + 1','TypeMismatch'],
 ['def f(n: int) -> type:\n    return n(3)','TypeMismatch'],
 ['def f(T: type) -> type:\n    return T\n    return int','Syntax'],
 ['def f(T: u8) -> type:\n    return T','Syntax'],
 ['def f(T: type) -> type:\n    x = 1','Syntax']
])reject(bad+stub,code);
reject(defs+'def f(x: Bytes):\n    return 0','TypeMismatch',7);
reject(defs+'type Bad = specialize(Array, 2)'+stub,'TypeMismatch',7);
reject(defs+'def f(n: int, x: Bytes(n)):\n    return 0','UnknownType',7);
reject('type A = u8\n','Syntax',1);
reject(stub+'type A = u8','Syntax',4);
reject('type Pixel = Array(u8,4)\n\ndef f(x: Pixel):\n    return x[4]','OutOfBounds',4);
reject('type X = Array(int, 2)\ndef f():\n    x: X = [1]\n    return 0','TypeMismatch',3);
for(const old of ['==','!=','<','<=','>','>=']){
 const src='def f(xs: int['+old+'4]):\n    return len(xs)';
 reject(src,'Syntax',1);
 assert.match(R.check(src).message,/Array.*Buffer.*require/);
 assert.equal(emit(src).ok,false);
}

// Keep the checked, narrowed machine path, including after a comma inside a type.
for(const [annotation,plain] of [['Array(int, 4)','int[=4]'],['Buffer(int, 8)','int[8]'],['Array(u8, 4)','u8[=4]']]){
 const body='def f(xs: T, n: int):\n    return sum(xs) + n';
 same('type T = '+annotation+'\n'+body,'\n'+body.replace('T',plain));
 same(body.replace('T',annotation),body.replace('T',plain));
}
for(const policy of ['Wrap','Clamp']){
 const body='def m(x: T) -> T:\n    return x - x';
 same('type T = '+policy+'(u8)\n'+body,'\n'+body.replaceAll('T',policy.toLowerCase()+' u8'));
}
console.log('PASS',accepted,'type programs,',rejected,'diagnostics,',equivalent,'identical C++ kernels');
