'use strict';
const assert=require('node:assert/strict'),R=require('../src/errors'),emit=require('../src/emit');
let cases=0,kernels=0;
function run(source,args,want){
 const r=R.run(source,args);
 assert.equal(r.ok?r.value:r.code,want,source+'\n'+r.message);
 cases++;
}
function reject(decl,code){
 const r=R.check(decl+'\ndef f():\n    return 0');
 assert.equal(r.code,code+'Error',decl+'\n'+r.message);
 cases++;
}
function same(source,reference){
 const a=emit(source),b=emit(reference);
 assert.ok(a.ok&&a.fast,source+'\n'+a.message);
 assert.ok(b.ok&&b.fast,reference+'\n'+b.message);
 assert.equal(a.code,b.code,source);
 kernels++;
}
const total=t=>'def total(xs: '+t+'):\n    return sum(xs)';
const readings='type readings = int{-100..100}[1024]\n'+total('readings');
run(readings,[[]],0n);
run(readings,[[-100,3,100]],3n);
run(readings,[Array(1024).fill(100)],102400n);
run(readings,[Array(1025).fill(0)],'CapacityError');
for(const n of [-101,101])run(readings,[[n]],'InvalidError');
same(readings,'\n'+total('Buffer(Int(-100,100),1024)'));
const energy=t=>'def energy(xs: '+t+'):\n    return sum(x * x for x in xs if x > 0)';
const program='type sample = int{-100..100}\ntype readings = sample[1024]\n'+energy('readings');
run(program,[[-3,1,5,2]],30n);
same(program,'\n\n'+energy('int{-100..100}[1024]'));
for(const t of ['int[]','u8[128]','bit[=8]','int[=2][=3]']){
 same('type values = '+t+'\n'+total('values'),'\n'+total(t));
}
run('type ints = int[]\ndef f():\n    xs: ints = []\n    xs.append(7)\n    return xs[0]',[],7n);
run('type flags = bool[]\ndef f(xs: flags):\n    return len(xs)',[[1,0,1]],3n);
run('type sample = int{-100..100}\ntype chunk(n: int) = sample[n * 2]\n'+total('chunk(2)'),[[1,2,3,4]],10n);
run('def pair(t: type) -> type:\n    return t[=2]\n'+total('pair(byte)'),[[1]],'InvalidError');
run('type open(t: type) = t[]\n'+total('open(int)'),[[4,5,6]],15n);
run('type rows = int[=2]\ntype grid = rows[=3]\ndef f(xs: grid):\n    return xs[1][0]',[[1,2,3,4,5,6]],4n);
run('type triple = array(byte)\n'+total('triple(3)'),[[2,4,8]],14n);
run('type apply(f,t,n) = f(t,n)\n'+total('apply(buffer,byte,4)'),[[8,16]],24n);
for(const [t,lo,hi] of [['bit',0,1],['byte',0,255],['word',0,65535],['uint(3)',0,7],['sint(3)',-4,3],
 ['packed(bit[=5])',0,31],['signed(bit[=5])',-16,15]]){
 const id='def f(x: '+t+'):\n    return x';
 for(const n of [lo,hi])run(id,[n],BigInt(n));
 for(const n of [lo-1,hi+1])run(id,[n],'InvalidError');
}
for(const [t,want] of [['wrap byte',0n],['wrap(byte)',0n],['clamp uint(8)',255n],['unlim byte',256n]]){
 run('type count = '+t+'\ndef f(x: count):\n    return x + 1',[255],want);
}
run('type apply(f,t) = f(t)\ndef f(x: apply(wrap,byte)):\n    return x + 1',[255],0n);
run('def f(x: byte) -> result(fit byte):\n    return x + 1',[255],'OverflowError');

// Type aliases are fallbacks. Existing names keep their meaning.
run('type byte = wrap byte\ndef f(x: byte):\n    return x+1',[255],0n);
run('type uint(n) = int{1..n}\ndef f(x: uint(3)):\n    return x',[0],'InvalidError');
run('from rust import u8 as byte\ndef f(x: byte):\n    return x+1',[255],0n);
run('record word:\n    n: int\ndef f(x: word):\n    return x.n',[-2],-2n);
run('const byte = 3\ntype triple = int[=byte]\n'+total('triple'),[[1,2,3]],6n);
run('def array(buffer):\n    return buffer+1\ndef f(array_arg: byte):\n    return array(array_arg)',[4],5n);

for(const op of ['==','!=','<','<=','>','>=']){
 reject('type xs = int['+op+'4]','Syntax');
 reject('type xs = packed(bit['+op+'4])','Syntax');
}
for(const t of ['int[0]','u8[=1000001]','int[=1001][=1000]'])reject('type xs = '+t,'Budget');
for(const t of ['int[int]','int[2][=3]','text[]','int[][]','int[=2][=2][=2]','packed(u8[])'])
 reject('type xs = '+t,'TypeMismatch');
reject('type xs = int[1 / 0]','DivideByZero');
reject('type xs = uint(129)[]','Range');
console.log('PASS',cases,'lowercase type checks and',kernels,'identical C++ kernels');
