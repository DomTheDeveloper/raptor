'use strict';
// node certified/tests/packed.js [--native]
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const cp=require('node:child_process'),os=require('node:os'),crypto=require('node:crypto');
const E=require('../src/engine'),R=require('../src/errors'),VM=require('../src/vm');
const layout=require('../src/layout'),fast=require('../src/fast');
const sample=fs.readFileSync(path.join(__dirname,'../../examples/foundation.rap'),'utf8');
const defs=sample.split('def encode')[0];
const encode='def f(x: Bit, a: Channel, b: Channel, c: Channel) -> PixelWord:\n    return ';
const automatic=E.compile(defs+encode+'packed(Pixel(x, RGB(a,b,c)))');
const manual=E.compile(defs+encode+'x * 32768 + a * 1024 + b * 32 + c');
const decode=E.compile(defs+'def f(w: PixelWord) -> PixelWord:\n    return packed(from_bits(Pixel, w))');
const plan=layout(automatic.records,'Pixel');
assert.equal(plan.bits,16);
assert.deepEqual(plan.fields.map(f=>f.shift),[15,10,5,0]);
assert.equal(R.run(sample,[1,31,0,31]).value,64543n);
assert.equal(R.run(sample,[0,31,0,31]).value,31775n);
assert.equal(R.run(sample,[2,31,0,31]).code,'InvalidError');
assert.equal(R.run(sample,[0,32,0,31]).code,'InvalidError');
assert.equal(R.run(defs+'def f():\n    return packed_width(Pixel)',[]).value,16n);
for(let i=0;i<65536;i++){
 const fields=[i>>>15,(i>>>10)&31,(i>>>5)&31,i&31],word=BigInt(i);
 assert.equal(layout.pack(plan,fields),word);
 assert.deepEqual(layout.unpack(plan,word),fields.map(BigInt));
 assert.equal(VM.execute(automatic,fields).value,word);
 assert.equal(VM.execute(decode,[i]).value,word);
}
const sparse='object P:\n    x: Int(-3, 3)\n    y: Bit\n    fixed: Int(7,7)\n';
const p=layout(E.compile(sparse+'def f(p: P):\n    return packed(p)').records,'P');
assert.equal(p.bits,4);
for(let w=-1;w<=16;w++){
 const r=R.run(sparse+'def f():\n    return from_bits(P, '+w+').y',[]);
 if(w<0||w>=14){
  assert.equal(r.code,'RangeError');
  assert.throws(()=>layout.unpack(p,w),RangeError);
 }else{
  assert.deepEqual(layout.unpack(p,w),[BigInt((w>>1)-3),BigInt(w&1),7n]);
  assert.equal(r.value,BigInt(w&1));
 }
}
assert.throws(()=>layout.pack(p,[0,0,6]),RangeError);
assert.throws(()=>layout.pack(p,[0,0]),RangeError);
assert.throws(()=>layout.pack(p,[0,0,Number.MAX_SAFE_INTEGER+1]),TypeError);
assert.equal(R.check(sparse+'def f(w: UInt(4)):\n    return from_bits(P,w).y').code,'RangeError');
assert.equal(R.check(sparse+'def f():\n    return packed(P(4,0,7))').code,'RangeError');
assert.equal(R.check('object U:\n    x: int\ndef f(p: U):\n    return packed(p)').code,'UnsupportedError');
assert.equal(R.run(defs+'def packed(a):\n    return a+1\ndef f():\n    return packed(4)',[]).value,5n);
const gen=f=>fast(f,'raptor_probe');
const [src,ref,round]=[automatic,manual,decode].map(gen);
assert.ok(src&&ref&&round);
assert.equal(src,ref);
console.log('PASS 65,536 pixel encodings, 65,536 round trips, signed and singleton fields, rejection of spare codes and high bits');
if(process.argv.includes('--native')){
 const cwd=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-packed-'));
 const cc=process.env.CXX||'g++',opts={cwd,encoding:'utf8',timeout:120000};
 const compile=(source,flags)=>cp.execFileSync(cc,['-std=c++17','-O3','-march=native',...flags,'-x','c++','-'],{...opts,input:source});
 const abi='\nextern "C" bool encode(int64_t x,int64_t a,int64_t b,int64_t c,int64_t* out){return raptor_probe_try(x,a,b,c,out);}\n';
 try{
  const object=s=>{
   compile(s+abi,['-c','-o','unit.o']);
   return fs.readFileSync(path.join(cwd,'unit.o'));
  };
  const a=object(src),b=object(ref);
  assert.ok(a.length>0&&a.equals(b));
  console.log('Identical native objects, SHA256',crypto.createHash('sha256').update(a).digest('hex'));
  const test=src+abi+round.replaceAll('raptor_probe_try','pixel_roundtrip')+`
#include <cassert>
int main(){
 int64_t out=-1;
 for(int i=0;i<65536;i++){
  assert(encode(i>>15,(i>>10)&31,(i>>5)&31,i&31,&out)&&out==i);
  out=-1;
  assert(pixel_roundtrip(i,&out)&&out==i);
 }
 out=-1;
 assert(!encode(1,0,0,32,&out)&&out==-1);
 assert(!encode(-1,0,0,0,&out)&&out==-1);
 assert(!encode(0,0,0,0,nullptr));
 assert(!pixel_roundtrip(-1,&out)&&out==-1);
 assert(!pixel_roundtrip(65536,&out)&&out==-1);
}`;
  compile(test,['-fsanitize=undefined','-fno-sanitize-recover=all','-o','check']);
  cp.execFileSync(path.join(cwd,'check'),[],opts);
  console.log('PASS native exhaustive pixel encoding and round trips with UBSan, invalid inputs and output guards');
 }finally{fs.rmSync(cwd,{recursive:true,force:true})}
}
for(const [policy,output] of [['Wrap',0n],['Clamp',255n],['Zero',0n]]){
 const prefix='policy Zero(x,lo,hi) = lo\nobject Small:\n    x: '+policy+'(Byte)\ndef use():\n    ';
 for(const body of ['return from_bits(Small,255).x + 1','item = from_bits(Small,255)\n    return item.x + 1']){
  assert.equal(R.run(prefix+body,[]).value,output);
 }
}
for(const value of ['packed(P(log_value(2)))','packed(from_bits(Alias,log_value(2)))']){
 const s='record P:\n    a: Byte\ntype Alias = P\ndef log_value(x: Byte) -> Byte:\n    print(x)\n    return x\ndef f():\n    return log_value(1) + '+value+' + packed_width(Alias)';
 const out=[],r=R.run(s,[],{writeLine:x=>{out.push(String(x));return true}});
 assert.equal(r.value,11n,r.message);
 assert.deepEqual(out,['1','2']);
}
console.log('PASS transparent object aliases, exactly-once evaluation order and field policies after decoding');
