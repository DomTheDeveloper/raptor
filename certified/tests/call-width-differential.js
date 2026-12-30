// Compile independently and compare the generated checked kernels with the integer VM.
'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),cp=require('node:child_process');
const W=require('../src/width'),E=require('../src/engine'),fast=require('../src/fast');
const Base=require('../src/engine'),VM=require('../src/vm');
const dir=fs.mkdtempSync(require('path').join(require('os').tmpdir(),'call-diff-'));
const original=process.cwd();process.chdir(dir);
try{
const L=-(1n<<63n),H=-1n-L,U=(1n<<64n)-1n;
const signed=[L,L+1n,-65536n,-129n,-128n,-1n,0n,1n,2n,127n,128n,65536n,H-1n,H];
const unsigned=[0n,1n,2n,255n,65535n,1n<<32n,H-1n,H,H+1n,U-1n,U];
const tests=[];
for (const mode of ['wrap','clamp'])for(const type of ['i8','u8','i16','u16','i32','u32']){
 const T=mode+' '+type;
 tests.push(`def mix(x: ${T}, y: ${T}) -> ${T}:
    t: ${T} = x * y
    t -= y
    return t + x
def mid(x: ${type}, y: ${type}):
    a = mix(x,y)
    b = mix(y,x)
    a = mix(a,b)
    return a + mix(x,y)
def end(x: ${type}, y: ${type}):
    return mid(x,y) - mid(y,x) + mid(x,y)`);
}
for(const mode of ['wrap','clamp'])for(const type of ['i64','u64']){
 const T=mode+' '+type;
 tests.push(`def h(x: ${T}, y: ${T}) -> ${T}:
    return x + y
def end(x: ${type}, y: ${type}) -> ${type}:
    return h(h(x,y),h(y,x))`);
}
for (const expr of ['min(x,y)','max(x,y) % 9223372036854775808','x % y','x / y','(x * y) % 9223372036854775808','(x * y) / 18446744073709551615']) {
 const nz=expr.endsWith(' y')?'    require y != 0\n':'';
 tests.push(`def blend(x,y):
${nz}    return ${expr}
def end(x: i64, y: u64):
${nz}    return blend(x,y)`);
}
tests.push(`def product(x,y):
    return x * y
def end(x: i64, y: i64):
    return product(x,y) / 9223372036854775809`,
`def product(x: u64,y: u64):
    return x * y
def end(x: u64, y: u64) -> u64:
    return product(x,y) / 18446744073709551615`,
`def rema(x,y):
    require y != 0
    return x % y
def end(x: i64, y: i64):
    require y != 0
    return rema(x,y)`);
tests.push(`def highword(x: u64, y: u64) -> u64:
    return (x*y) / 18446744073709551616
def entry(x: u64, y: u64) -> u64:
    return highword(x,y)`);
const restrictions=[
 (h,m)=>{h.params[0].floor=-127n},
 (h,m)=>{h.params[0].ceiling=126n},
 (h,m)=>{h.body[0].ceiling=126n},
 (h,m)=>{h.body[0].floor=-127n},
 (h,m)=>{h.body[0].nonzero=true},
 (h,m)=>{h.body[1].fit=[{k:'zero'}]},
 (h,m)=>{h.body[1].fit=[{k:'under',limit:-127n}]},
 (h,m)=>{h.floor=-127n},
 (h,m)=>{h.ceiling=126n},
 (h,m)=>{m.body.at(-1).e.fits[0]=[{k:'under',limit:-127n}]},
 (h,m)=>{m.body.at(-1).e.fits[1]=[{k:'over',limit:126n}]},
 (h,m)=>{m.body.at(-1).e.fits[1]=[{k:'zero'}]},
];
const base=E.compile(tests[0].replace('return a + mix(x,y)','return mix(x,y)'),{identities:false});
for (const mutate of restrictions){
 const graph=structuredClone(base); mutate(...graph);
 assert.equal(W.callPlan(graph),null,String(mutate));
}
const pairs=(a,b)=>a.flatMap(x=>b.map(y=>[x,y]));
const lines=['#include <cassert>'],main=['int main(){'];let comparisons=0,accepted=0;
for (const [i,source] of tests.entries()) {
 const opts={identities:false};
 const baseline=Base.compile(source,opts),f=E.compile(source,opts),entry=f.at(-1);
 assert.equal(W.plan(entry),null);
 const p=W.callPlan(f);assert.ok(p,source);
 const name='raptor_diff'+i,code=fast(f,name);
 assert.match(code.split('bool '+name+'_try(')[1]||'', /foldResult = \(\[\]/,source);
 lines.push(code);
 const vals=param=>{
  if(fast.unsigned(param))return unsigned;
  const [l,h]=param.domain;
  if(l===L)return signed;
  return [...new Set([L,l-1n,l,l+1n,-1n,0n,1n,2n,63n,127n,128n,h-1n,h,h+1n,H])];
 };
 const out=fast.unsigned(entry)?'uint64_t':'int64_t';
 const params=entry.params.map(x=>fast.unsigned(x)?'uint64_t':'int64_t');
 main.push(`{struct Case{${params[0]} x; ${params[1]} y; bool ok; ${out} expected;}; const Case cases[]={`);
 for(const args of pairs(...entry.params.map(vals))){
  const r=VM.execute(baseline,args,{perceus:false});comparisons++;accepted+=Number(r.ok);
  main.push(`{${args.map(W.literal)}, ${r.ok}, ${W.literal(r.ok?r.value:42n)}},`);
 }
 main.push(`}; for(const auto &c:cases){${out} actual=42;assert(${name}_try(c.x,c.y,&actual)==c.ok);assert(actual==c.expected);}}`);
}
fs.writeFileSync('diff.cpp',[...lines,...main,'}'].join('\n'));
cp.execFileSync('g++',['-std=c++17','-O2','-Wall','-Wextra','-Werror','-fsanitize=undefined','-fno-sanitize-recover=all','diff.cpp','-o','diff'],{env:{...process.env,TMPDIR:dir}});
cp.execFileSync('./diff');console.log({refusals:restrictions.length,graphs:tests.length,comparisons,accepted,rejected:comparisons-accepted});

}finally{process.chdir(original);fs.rmSync(dir,{recursive:true,force:true})}
