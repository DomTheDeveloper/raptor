'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {execFileSync}=require('node:child_process');
const W=require('../src/width'),E=require('../src/engine'),VM=require('../src/vm'),emit=require('../src/emit');
const program=(params,body)=>'def f('+params+'):\n    '+body.split(';').join('\n    ');
const pair=(type,expr)=>program('x: '+type+', y: '+type,'return '+expr);
const read=source=>W.plan(E.compile(source).at(-1));
const check=source=>{
 const p=read(source);assert.ok(p,source);assert.deepEqual(JSON.parse(JSON.stringify(p)),p);
 return p;
};
for(const bits of [8,16,32,64]){
 const t='u'+bits,larger='u'+2*bits,top=2n**BigInt(bits)-1n;
 const avg=check(pair(t,'(x+y)/2'));
 assert.equal(avg.semantics,'integer');
 assert.deepEqual(avg.inputs.map(x=>x.type),[t,t]);
 assert.equal(avg.output.type,t);
 assert.equal(avg.output.hi,String(top));
 assert.equal(avg.pattern,'average');
 assert.equal(avg.compute.type,larger);
 assert.equal(avg.intermediates[0].type,larger);
 assert.equal(avg.intermediates[0].hi,String(top*2n));
 assert.equal(avg.intermediates[1].compute.type,larger);
 assert.equal(avg.scalar.bits,Math.max(bits*2,32));
 assert.deepEqual(avg.vector,{bits:bits*2,lanes:256/(bits*2)});
 if(bits<64){
  const add=check(pair(t,'y+x'));
  assert.equal(add.pattern,'add');
  assert.equal(add.output.type,larger);
 }
 for(const how of ['wrap','clamp']){
  const p=check(pair(how+' '+t,'x+y'));
  assert.equal(p.pattern,how+'_add');assert.equal(p.semantics,how);
  assert.equal(p.output.type,t);assert.equal(p.output.hi,String(top));
 }
}
const inferred=check(program('x,y','require 0 <= x < 256;require 255 >= y >= 0;t = x+y;return t / 2'));
assert.equal(inferred.pattern,'average');
assert.deepEqual(inferred.inputs.map(x=>x.type),['u8','u8']);
const clipped=check(program('x: u16','require x < 128;require x != 0;return 100/x'));
assert.deepEqual(clipped.inputs[0],{name:'x',type:'u8',signed:false,bits:8,lo:'0',hi:'127',semantics:'fit',nonzero:true});
assert.equal(check(pair('u16','x*y')).scalar.type,'u32'); // 65535² exceeds INT_MAX
assert.equal(check(pair('i64','x % -1')).scalar.type,'i128'); // quotient must fit, too
assert.equal(check(pair('u8','clamp u8(wrap u8(x+y)+y)')).semantics,'mixed');
assert.equal(check(program('x: u8, y: u8','t = x;t += y;return t')).pattern,'add');
for(const s of [
 pair('u8','x+x'),pair('wrap u8','(x+y)/2'),pair('clamp u8','(x+y)/2'),
 pair('u8','(x+y)%255'),pair('u8','min(x+y,254)'),pair('u8','(x+y)/3'),
 pair('wrap int[0..9]','x+y'),pair('clamp int[1..200]','x+y'),
 program('x:u8, y:u8','t = x;t += x;return t/2')
])assert.equal(check(s).pattern,'other',s);
for(const s of [
 program('x','return x'),program('x','require x>=0;return x/2'),
 program('x: u8,y: u8','require x<y;return x+y'),
 program('x: u8','print(x);return x'),program('x: u8','return 1 if x>0 else 0'),
 program('xs: int[=3]','return xs[0]'),pair('u64','x+y'),pair('u64','x*y*y%251'),
 pair('i64','x / -1'),pair('u8','x * 340282366920938463463374607431768211456 % 256')
])assert.equal(read(s),null,s);

// Every byte pair against small independent arithmetic definitions, including
// types where the addition has to wrap/saturate before the division.
const code=['#include <stdint.h>','#include <cassert>','#include <iostream>','int main(){',
 'for (unsigned x=0; x<=255; ++x) for (unsigned y=0; y<=255; ++y){'];
const exhaustive=[
 ['u8','x+y','x+y'],['u8','(x+y)/2','(x+y)/2'],
 ['wrap u8','x+y','(x+y)%256'],['clamp u8','x+y','(x+y>255?255:x+y)'],
 ['wrap u8','(x+y)/2','((x+y)%256)/2'],['clamp u8','(x+y)/2','(x+y>255?255:x+y)/2']
];
for(const [type,expr,want] of exhaustive)
 code.push('assert('+W.scalar(check(pair(type,expr)),['x','y'])+' == ('+want+'));');
code.push('}');

// VM comparisons at boundaries and in the interior. Compile the expression
// once per kernel, retaining variables for the undefined-behavior sanitizer.
const expected=[];
function values(p){
 const lo=BigInt(p.lo),hi=BigInt(p.hi);
 return [...new Set([lo,lo+1n,-2n,-1n,0n,1n,2n,(hi+lo)/2n,hi-1n,hi])]
  .filter(x=>x>=lo&&x<=hi&&!(p.nonzero&&x===0n));
}
function compare(source){
 const fns=E.compile(source,{identities:false}),p=W.plan(fns.at(-1));
 assert.ok(p,source);
 const xs=p.inputs.map((x,i)=>'a'+i);
 code.push('{');
 for(const [i,x] of p.inputs.entries()){
  code.push('const '+W.ctype(x.type)+' vals'+i+'[] = {'+values(x).map(W.literal).join(',')+'};');
  code.push('for (auto '+xs[i]+' : vals'+i+') {');
 }
 code.push('std::cout << +'+W.scalar(p,xs)+' << "\\n";','}'.repeat(xs.length+1));
 const walk=args=>{
  if(args.length<p.inputs.length){for(const v of values(p.inputs[args.length]))walk([...args,v]);return}
  const r=VM.execute(fns,args);
  assert.ok(r.ok,source);assert.ok(r.value>=BigInt(p.output.lo)&&r.value<=BigInt(p.output.hi),source);
  expected.push(String(r.value));
 };
 walk([]);
}
for(const bits of [8,16,32,64]){
 for(const prefix of ['i','u','clamp i','wrap i','clamp u','wrap u']){
  const t=prefix+bits;
  compare(pair(t,'(x+y)/2'));
  if(bits<64||prefix.includes(' '))compare(pair(t,'x*y'));
 }
}
for(const s of [
 program('x: i64','return x % -1'),program('x: i64','return (x / -1) / 2'),
 program('x: i32, y: i16','require y != 0;return x/y + x%y'),
 program('x: i8, y: u8','require y != 0;return x/y - x%y'),
 program('x: u64, y: i64','return (x-y) % 65537'),
 program('x: u8','return (340282366920938463463374607431768211455-x)%17'),
 program('x: u8','return (-170141183460469231731687303715884105728+x)%23'),
 program('x: u8','return x*(-9223372036854775808)%7'),
 program('x: u8, y: u8','t = x;t += y;t *= t;return t/2'),
 program('x: u8, y: u8','t = x;t += x;return t/2'),
 pair('u8','clamp u8(wrap u8(x+y)+y)'),pair('wrap int[-10..12]','x*y+x'),
 pair('i32','x*x'),pair('i16','max(x,y)-min(x,y)'),pair('u16','x-y')
])compare(s);

// Check both entry points of the emitted program. The native call must reject
// before narrowing. The exact retry may alias an input with its output, even
// when the input is a GMP number too large to arrive through the word ABI.
const U=(1n<<64n)-1n,L=-(1n<<63n),H=-1n-L;
const guards=[
 [program('x,y','require 0 <= x < 256;require 0 <= y < 256;return (x+y)/2'),
  [[-1,4],[7,-1],[256,7],[7,256],[0,0],[254,255],[255,255],[1n<<100n,1]]],
 [program('x: u16','require x < 128;require x != 0;return 100/x'),[[-1],[0],[1],[127],[128],[256]]],
 [program('x: u64','require x >= 18446744073709551614;return x-18446744073709551614'),
  [[0n],[U-2n],[U-1n],[U],[U+1n]]],
 [program('x: i64','require x <= -9223372036854775807;return x+9223372036854775808'),
  [[L-1n],[L],[L+1n],[L+2n],[0]]],
 ['def f(x: u64,y: u64) -> u64:\n    return (x+y)/2',[[0n,U],[U-1n,U],[U,U],[U,U+1n]],true],
 [program('x,y','return x+y'),[[L,1],[L,-1],[H,1],[1n<<100n,-7]]]
];
const native=[];
for(const [i,[src,cases,unsigned]] of guards.entries()){
 const fns=E.compile(src),name='raptor_guard'+i;
 const cpp=emit(src,name,{lanes:false,tight:false,smart:false});
 assert.ok(cpp.ok&&cpp.fast,src);
 if(i<guards.length-1)assert.ok(cpp.widths&&cpp.code.includes('foldResult'),src);
 // Share the runtime preamble once, retaining each distinct generated kernel.
 const start=cpp.code.indexOf('static inline bool '+name+'_try(');
 assert.ok(start>0);
 native.push(cpp.code.slice(i?start:0).replace('int main(','int '+name+'_cli('));
 for(const raw of cases){
  const args=raw.map(BigInt),r=VM.execute(fns,args),xs=args.map((_,j)=>'a'+j);
  const commit=r.ok?'Z("'+r.value+'")':xs[0];
  code.push('{',...args.map((x,j)=>'Z '+xs[j]+'("'+x+'");'));
  if(args.every(x=>x>=L&&x<=U)){
   const fits=r.ok&&r.value>=L&&r.value<=(unsigned?U:H);
   const call=name+'_try('+args.map(W.literal).join(',')+', &answer)';
   code.push((unsigned?'uint64_t':'int64_t')+' answer = 42;',
    'assert('+(fits?'':'!')+call+'); assert(answer == '+(fits?W.literal(r.value):'42')+');');
  }
  code.push('const Answer exact = '+name+'_exact('+xs.join(',')+');',
   'assert(exact.error == "'+(r.ok?'':r.code)+'");',
   'const Z expected = '+commit+';',
   'assert('+name+'_into('+xs.join(',')+', a0) == exact.error);',
   'assert(a0 == expected && (!exact || exact.value == expected));','}');
 }
}
code.unshift(...native);
code.push('}');
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-width-'));
try{
 fs.writeFileSync(path.join(dir,'test.cpp'),code.join('\n'));
 execFileSync('g++',['-std=c++17','-O2','-Wall','-Wextra','-Werror','-fsanitize=undefined','-fno-sanitize-recover=all','test.cpp','-lgmpxx','-lgmp','-o','test'],{cwd:dir});
 const actual=execFileSync(path.join(dir,'test'),{encoding:'utf8'}).trim().split('\n');
 assert.deepEqual(actual,expected);
 console.log('Widths: '+expected.length+' native VM comparisons, '+guards.flatMap(x=>x[1]).length+' guard cases and '+65536*exhaustive.length+' exhaustive byte cases.');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
