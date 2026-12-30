'use strict';
// Run with node certified/tests/call-width.js. The generated entry is compared
// with the interpreter before the native optimizer sees the inputs.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {execFileSync}=require('node:child_process');
const W=require('../src/width'),E=require('../src/engine'),VM=require('../src/vm'),emit=require('../src/emit');
const local=`def transform(x: u16, y: u16) -> u32:
    t = x * y
    t += x
    return t
def combine(x: u8, y: u8):
    t = transform(x + 1, y)
    t += transform(y, x + 1)
    return t + transform(x + 1, y)`;
const mixed=`def capped(x: clamp u8, y: clamp u8) -> clamp u8:
    return x + y
def rotated(x: wrap u8, y: wrap u8) -> wrap u8:
    return x + y
def combine(x: u8, y: u8):
    return capped(x, y) * 256 + rotated(x, y)`;
const division=`def remainder(x, y):
    require y != 0
    return x % y
def combine(x: i64, y: i64):
    require y != 0
    return remainder(x, y)`;
const average=`def average(x: u64, y: u64) -> u64:
    return (x + y) / 2
def combine(x: u64, y: u64) -> u64:
    return average(average(x, y), x)`;
const product=`def product(x: u64, y: u64):
    return x * y
def high(x: u64, y: u64) -> u64:
    return product(x,y) / 18446744073709551615`;
const distance=`def scaled_distance(x, y):
    require x >= 0
    require y >= 0
    d = x - y
    return d * d / (x + y + 1)
def spread(x: u16, y: u16, z: u16):
    return scaled_distance(x, y) + scaled_distance(y, z) + scaled_distance(z, x)
def score(a: u16, b: u16, c: u16, d: u16):
    return spread(a, b, c) + spread(b, c, d) + spread(a, b, c)`;
const L=-(1n<<63n),H=-1n-L,U=(1n<<64n)-1n;
const pairs=xs=>xs.flatMap(x=>xs.map(y=>[x,y]));
const bytes=pairs([-1,0,1,17,127,128,254,255,256]);
const suites=[
 [local,bytes],[mixed,bytes],[division,pairs([L,L+1n,-2,-1,0,1,2,H])],
 [average,pairs([0,1,2,H,H+1n,U-1n,U]),true],
 [product,pairs([0,1,2,H,H+1n,U-1n,U]),true],
 [distance,[[0,0,0,0],[0,65535,0,65535],[65535,0,65535,0],[1,50000,20,7],[1,2,65536,0],[-1,1,2,3]]]
];
const kernels=[],main=['#include <cassert>','int main() {'];
let comparisons=0;
for(const [i,[source,cases,unsigned]] of suites.entries()){
 const functions=E.compile(source,{identities:false}),entry=functions.at(-1);
 assert.equal(W.plan(entry),null);
 const plan=W.callPlan(functions);
 assert.ok(plan,source);assert.deepEqual(JSON.parse(JSON.stringify(plan)),plan);
 if(source===local)assert.equal(plan.intermediates.filter(x=>x.op==='*').length,2);
 if(source===division)assert.equal(plan.scalar.type,'i128');
 if(source===product)assert.equal(plan.scalar.type,'u128');
 if(source===distance)assert.equal(plan.intermediates.filter(x=>x.op==='/').length,5);
 const name='raptor_calls'+i,cpp=emit(source,name,{tight:false,smart:false,lanes:false});
 assert.ok(cpp.ok&&cpp.fast,source);
 const start=cpp.code.indexOf('static inline bool '+name+'_try_h0(');
 assert.ok(start>0);
 const body=cpp.code.split('static inline bool '+name+'_try(')[1].split('\n}')[0];
 assert.match(body,/foldResult/);assert.doesNotMatch(body,/_try_h/);
 kernels.push(cpp.code.slice(i?start:0).replace('int main(','int '+name+'_cli('));
 for(const raw of cases){
  const args=raw.map(BigInt),r=VM.execute(functions,args),xs=args.map(W.literal);
  const expected=r.ok?W.literal(r.value):'42';
  main.push('{',(unsigned?'uint64_t':'int64_t')+' answer = 42;',
   'assert('+(r.ok?'':'!')+name+'_try('+xs.join(',')+', &answer));',
   'assert(answer == '+expected+');',
   'const Answer exact = '+name+'_exact('+args.map(x=>'Z("'+x+'")').join(',')+');',
   'assert(exact.error == "'+(r.ok?'':r.code)+'");');
  if(r.ok)main.push('assert(exact.value == Z("'+r.value+'"));');
  main.push('}');comparisons++;
 }
 main.push('assert(!'+name+'_try('+entry.params.map(()=>'1').join(',')+', nullptr));');
 if(source===local||source===mixed){
  const want=source===local?'2*((x+1)*y+x+1)+y*(x+1)+y':'(x+y>255 ? 255 : x+y)*256+(x+y)%256';
  main.push('for(int64_t x=0;x<256;++x)for(int64_t y=0;y<256;++y){',
    'int64_t answer; assert('+name+'_try(x,y,&answer)); assert(answer == '+want+'); }');
 }
}
main.push('}');
const base=E.compile(local,{identities:false});
const invalid=[
 (h,m)=>{h.params[0].domain=[0n,255n]},
 (h,m)=>{h.domain=[0n,255n]},
 (h,m)=>{h.body[0].domain=[0n,255n]},
 (h,m)=>{h.body[1].fit=[{k:'over',limit:255n}]},
 (h,m)=>{h.body.at(-1).fit[0].check=true},
 (h,m)=>{m.body.at(-1).e.b.fits[0][0].check=true},
 (h,m)=>{h.body.at(-1).e=m.body[0].e},
 (h,m)=>{m.body[0].e.args.pop()},
 (h,m)=>{m.body[0].e.name='unknown'},
 (h,m)=>{h.params[1].nonzero=true},
 (h,m)=>{h.params[0].changed=true},
 (h,m)=>{h.externalIO=true},
 (h,m)=>{h.service=true},
 (h,m)=>{h.deep=true},
 (h,m)=>{h.requires=[{}]},
 (h,m)=>{h.body[0].e.check=true},
 (h,m)=>{h.body[0].e.op='/'},
 (h,m)=>{h.body[0].e={k:'num',v:1n<<128n}},
 (h,m)=>{h.body.splice(1,0,...Array(127).fill(h.body[1]))}
];
for(const mutate of invalid){
 const graph=structuredClone(base);mutate(...graph);
 assert.equal(W.callPlan(graph),null,String(mutate));
}
const guarded=E.compile(division);
guarded.at(-1).body[0].e.need.check=true;
assert.equal(W.callPlan(guarded),null);
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-calls-'));
try{
 fs.writeFileSync(path.join(dir,'test.cpp'),[...kernels,...main].join('\n'));
 execFileSync('g++',['-std=c++17','-O2','-Wall','-Wextra','-Werror','-fsanitize=undefined','-fno-sanitize-recover=all','test.cpp','-lgmpxx','-lgmp','-o','test'],{cwd:dir});
 execFileSync(path.join(dir,'test'));
 console.log('Call widths: '+comparisons+' native/VM cases, 131072 exhaustive byte pairs, '+(invalid.length+1)+' refusals.');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
