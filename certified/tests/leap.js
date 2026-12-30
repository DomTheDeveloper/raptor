'use strict';
/* Trips taken together: every loop here is compiled to C++ with leaps from the first trip
   on, and its answers must match a loop in this file that runs trip by trip.
   leap.js [K/N] runs a part. */
const at=process.argv.indexOf('--src'),src=at>0?require('node:path').resolve(process.argv[at+1]):__dirname+'/../src';
const emit=require(src+'/emit.js'),{leap}=require(src+'/leap.js'),R=require(src+'/engine.js');
const fs=require('node:fs'),path=require('node:path'),{execFileSync}=require('node:child_process');
const [part,parts]=(/^\d+\/\d+$/.test(process.argv[2]||'')?process.argv[2]:'0/1').split('/').map(Number);
const big=10n**20n;let checks=0;
const eq=(a,b,m)=>{checks++;if(a!==b)throw Error(m+': '+a+' instead of '+b)};
// Each program: the variables with their start values, the loop, and the same loop in JavaScript.
const P=[];
const add=(vars,test,step,body,js,want='yes',inputs=[[0n,0n],[1n,big],[2n,-big],[3n,big+7n],[7n,5n],[40n,big],[65n,-3n*big],[130n,big]])=>P.push({vars,test,step,body,js,want,inputs});
const up=['i < n',1n],eqv=['i <= n',1n];
add({a:'m',b:'1',i:'0'},...up,['let t: int = a + b','a = b','b = t'],v=>{[v.a,v.b]=[v.b,v.a+v.b]});
add({a:'m',b:'2',c:'3',i:'0'},...up,['let t: int = a + b - 2 * c','a = b','b = c','c = t'],v=>{[v.a,v.b,v.c]=[v.b,v.c,v.a+v.b-2n*v.c]});
add({a:'m',i:'0'},...up,['a = 3 * a + 1'],v=>{v.a=3n*v.a+1n});
add({a:'m',i:'0'},...up,['a = a * 10 + i * i - 2 * i'],v=>{v.a=v.a*10n+v.i*v.i-2n*v.i});
add({a:'0',i:'0'},...up,['a = a + m'],v=>{v.a+=v.m});
add({a:'0',b:'m',i:'0'},...up,['a = a + b','b = 5 - b'],v=>{v.a+=v.b;v.b=5n-v.b});
add({a:'m',i:'1'},...eqv,['a = a * i'],v=>{v.a*=v.i});
add({a:'m',i:'1'},...eqv,['a = a * i + 1'],v=>{v.a=v.a*v.i+1n});
add({a:'m',i:'1'},...eqv,['a = a * (2 * i - 1) * i - i'],v=>{v.a=v.a*(2n*v.i-1n)*v.i-v.i});
add({a:'m',b:'1',i:'1'},...eqv,['let t: int = a * i + b','a = b','b = t'],v=>{[v.a,v.b]=[v.b,v.a*v.i+v.b]});
add({a:'m',b:'0',i:'1'},...eqv,['b = b + a','a = a * i'],v=>{v.b+=v.a;v.a*=v.i});
add({a:'m',b:'0',i:'1'},...eqv,['a = a * i','b = b + a'],v=>{v.a*=v.i;v.b+=v.a});
add({a:'m',b:'0',i:'1'},...eqv,['i = i + 1','a = a * i','b = b - a'],v=>{v.i+=1n;v.a*=v.i;v.b-=v.a},'inside');
add({a:'m',i:'n'},'i > 0',-1n,['a = a * i'],v=>{v.a*=v.i});
add({a:'m',i:'n'},'i >= 0',-1n,['a = a * 2 - i'],v=>{v.a=v.a*2n-v.i});
add({a:'m',i:'0'},'i < n',3n,['a = a * 2 + i'],v=>{v.a=v.a*2n+v.i});
add({a:'m',i:'0'},'i <= n',3n,['a = a * 2 + i'],v=>{v.a=v.a*2n+v.i});
add({a:'m',i:'n'},'i > 0',-4n,['a = a * i + 7'],v=>{v.a=v.a*v.i+7n});
add({a:'m',i:'n'},'i >= 0',-4n,['a = i * a'],v=>{v.a=v.i*v.a});
add({a:'m',i:'0'},'n > i',1n,['a = 0 - a * 2'],v=>{v.a=-v.a*2n});
add({a:'m',i:'0'},'n >= i',2n,['a = a * 7'],v=>{v.a*=7n});
add({a:'m',i:'0'},'i < 50',1n,['a = a * 7'],v=>{v.a*=7n});
add({a:'m',i:'0-20'},...up,['a = a * i + i * i * i'],v=>{v.a=v.a*v.i+v.i**3n});
add({a:'m',b:'1',i:'0'},...up,['a = 0','a = a + b','b = b * 3'],v=>{v.a=v.b;v.b*=3n});
add({a:'m',b:'1',i:'0'},...up,['b = a','a = 2'],v=>{v.b=v.a;v.a=2n});
// These are not linear, or the end is not known before the start.
add({a:'m',i:'0'},...up,['a = a * a % 1000003 + big'],v=>{const r=v.a*v.a%1000003n;v.a=r+big},'no');
add({a:'m',b:'1',i:'0'},...up,['a = a + b * b','b = b + 1'],v=>{v.a+=v.b*v.b;v.b+=1n},'no');
add({a:'m',b:'1',i:'0'},...up,['a = a + m * b','b = 0 - b'],v=>{v.a+=v.m*v.b;v.b=-v.b},'no');
add({a:'m',b:'0',i:'0'},...up,['if i % 2 == 0:','    b = b + a'],v=>{if(v.i%2n===0n)v.b+=v.a},'no');
const work=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'leap-'));
try{
 P.forEach((p,k)=>{
  if(k%parts!==part)return;
  const names=Object.keys(p.vars),inside=p.want==='inside',step=p.step>0n?'i = i + '+p.step:'i = i - '+-p.step;
  const text=e=>e.replace('big',String(big)),sum=names.map((n,j)=>(3+2*j)+' * '+n).join(' + ');
  const source='def main(n: int, m: int) -> int:\n'+names.map(n=>'    var '+n+': int = '+p.vars[n]+'\n').join('')+'    while '+p.test+':\n'+[...p.body.map(text),...inside?[]:[step]].map(x=>'        '+x+'\n').join('')+'    return '+sum+'\n';
  const fns=R.compile(source,{optimize:false}),found=leap(fns[0].body.find(s=>s.k==='while'));
  eq(!!found,p.want!=='no',source);
  const files=[1,0].map(on=>{
   const r=emit(source,'raptor_run',{leap:on?1:false,tight:false,smart:false});if(!r.ok)throw Error(r.message);
   eq(r.code.includes('tripsLeft('),!!on&&p.want!=='no','leaps in\n'+source);
   const f=path.join(work,k+'_'+on);fs.writeFileSync(f+'.cpp',r.code);if(on)execFileSync('g++',['-std=c++17','-O1','-fsanitize=undefined','-fno-sanitize-recover=all',f+'.cpp','-pthread','-lgmpxx','-lgmp','-o',f]);return f;
  });
  for(const [n,m] of p.inputs){
   const v={n,m};for(const x of names)v[x]=p.vars[x]==='n'?n:p.vars[x]==='m'?m:p.vars[x]==='0-20'?-20n:BigInt(p.vars[x]);
   const [,l,op,r]=/^(\w+) (\S+) (\w+)$/.exec(p.test),of=x=>/^\d/.test(x)?BigInt(x):v[x],ok=()=>{const a=of(l),b=of(r);return op==='<'?a<b:op==='<='?a<=b:op==='>'?a>b:a>=b};
   let guard=0;while(ok()&&guard++<1000){p.js(v);if(!inside)v.i+=p.step}
   const want=names.reduce((s,x,j)=>s+BigInt(3+2*j)*v[x],0n);
   eq(execFileSync(files[0],[String(n),String(m)]).toString().trim(),String(want),source+'main('+n+', '+m+')');
  }
 });
 // Far more trips than any run could make one by one.
 if(!part)for(const [body,n,want] of [
  ['    var s: int = '+big+'\n    var i: int = 1\n    while i <= n:\n        s = s + i * i\n        i = i + 1\n    return s\n',10n**18n,n=>big+n*(n+1n)*(2n*n+1n)/6n],
  ['    var s: int = '+big+'\n    var i: int = n\n    while i > 0:\n        s = s + 3\n        i = i - 7\n    return s\n',10n**18n,n=>big+3n*((n+6n)/7n)],
 ]){
  const r=emit('def main(n: int) -> int:\n'+body,'raptor_run',{tight:false,smart:false}),f=path.join(work,'far');fs.writeFileSync(f+'.cpp',r.code);
  execFileSync('g++',['-std=c++17','-O1',f+'.cpp','-pthread','-lgmpxx','-lgmp','-o',f]);eq(execFileSync(f,[String(n)],{timeout:20000}).toString().trim(),String(want(n)),body);fs.rmSync(f);
 }
}finally{fs.rmSync(work,{recursive:true,force:true})}
console.log('PASS '+checks+' checks of trips taken together.');
