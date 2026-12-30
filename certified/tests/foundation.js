'use strict';
const assert=require('node:assert/strict'),Num=require('../src/numbers'),R=require('../src/errors'),emit=require('../src/emit');
for(let n of [8,16,32,64,128,'size']){
 const w=n==='size'?64n:BigInt(n);
 const u=Num.range('u'+n),i=Num.range('i'+n);
 assert.deepEqual(u,[0n,2n**w-1n]);assert.deepEqual(i,[-(2n**(w-1n)),2n**(w-1n)-1n]);
}
const check=(s,a,y)=>{let r=R.run(s,a);assert.equal(r.value,BigInt(y),s+JSON.stringify(r,(_,v)=>typeof v==='bigint'?String(v):v))};
const reject=(s,code)=>{let r=R.check(s);assert.equal(r.code,code,s+JSON.stringify(r))};
const signature=t=>'def f(x: '+t+'):\n    return x';
for(const [t,n] of [['Bit',1],['Byte',8],['Word',16],['DWord',32],['QWord',64],['UInt(3)',3],['UInt(127)',127],['UInt128',128],['SInt(1)',-1],['SInt(9)',-9],['SInt128',-128],['ISize',-64],['USize',64]]){
 let [lo,hi]=n>0?[0n,2n**BigInt(n)-1n]:[-(2n**BigInt(-n-1)),2n**BigInt(-n-1)-1n];
 const s=signature(t);
 check(s,[lo.toString()],lo);check(s,[hi.toString()],hi);
 for(let x of [lo-1n,hi+1n])assert.equal(R.run(s,[x.toString()]).code,'InvalidError',s);
}
check('def f(x: Bits(4)):\n    return sum(x)',[[1,0,1,0]],2);
check('from rust import u8 as Byte\ndef f(x: Byte):\n    return x+1',[255],0);
check('type UInt(n)=Int(1,n)\ndef f(x: Word,y: UInt(7)):\n    return x+y',[65535,7],65542);
check('record Word:\n    v: Byte\ndef f(x: Word):\n    return x.v',[255],255);
check('const Byte = 5\ntype A = Bits(Byte)\ndef f(x: A):\n    return sum(x)',[[1,1,1,1,1]],5);
check('type Byte = SInt(10)\ndef f(x: Byte):\n    return x',[-13],-13);
check('type F(C: type, n: int) = C(n)\ndef f(x: F(UInt,8)) -> Wrap(Byte):\n    return x+1',[255],0);
check('type Byte = Wrap(Byte)\ndef f(x: Byte):\n    return x+1',[255],0);
check('def f(x: Array(Byte, 2)):\n    return sum(x)',[[200,220]],420);
check('type Shift(n: int{1..7},t: type)=Array(t,n)\ntype Triple = Shift(3)\ndef f(x: Triple(Byte)):\n    return sum(x)',[[255,255,255]],765);
for(let t of ['UInt(-1)','UInt(0)','SInt(129)','UInt(10 ** 44)'])reject(signature(t),'RangeError');
reject('type Shift(n: int{1..7},t: type)=Array(t,n)\ntype Triple = Shift(8)\ndef f():\n    return 0','RangeError');
for(let t of ['UInt','SInt(int)','Bits(SInt(4))'])reject(signature(t),'TypeMismatchError');
for(let n=0;n<128;n++)assert.ok(R.check(signature('SInt(128)')).ok);
for(let p of ['Wrap','Clamp','Fit']){
 const make=t=>'def f(x: '+p+'('+t+')):\n    return x - x';
 const by=emit(make('Byte')),u=emit(make('u8'));assert.ok(by.ok&&u.ok&&by.fast&&u.fast);
 assert.equal(by.code,u.code);
}
console.log('PASS foundation all bounds, shadowing, closures, policies, work isolation, C++ equivalence.');
for(const [t,n] of [['Packed(Bits(3))',3],['Packed(Bits(129))',129],['Packed(Array(Byte,512))',4096],['Packed(Array(Byte,3))',24],['Packed(Array(Array(Bit,3),4))',12],
                    ['Packed(Wrap(Byte))',8],['Packed(bool)',1],['Packed(Int(8,8))',0],['Packed(Int(-10,0))',4]]){
 check(signature(t),[(2n**BigInt(n)-1n).toString()],2n**BigInt(n)-1n);
 assert.equal(R.run(signature(t),[(2n**BigInt(n)).toString()]).code,'InvalidError');
}
for(const t of ['Packed(int)','Packed(Unlim(Byte))','Packed(Buffer(Bit,4))','Packed(text)','Packed(Result(Byte))'])
 reject(signature(t),'TypeMismatchError');
reject(signature('Packed(Bits(4097))'),'RangeError');
