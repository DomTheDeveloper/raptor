/* Loops that end for some inputs only, where no short formula says for which:
     x = 0, y = n, while x != y: x = x + 1, y = y / 2
   After a while x is above y, and stays there for ever. So a run soon shows what becomes of
   it. A trap is a condition such as x > y and x >= 1 that every trip keeps and that keeps the
   test true: a run that comes to it never ends. If each run ends or comes to a trap within
   some limit, every input is decided.
   Runs only suggest the traps. The prover shows that a trap keeps itself, as a nohalt def,
   and that the loop which also stops at a trap has a limit. */
const Fate=(()=>{
'use strict';
class Other extends Error{}
const over={'<':'>=','<=':'>','>':'<=','>=':'<','==':'!=','!=':'=='};
const big=1n<<700n;
function value(e,m){
 switch(e.k){
  case 'num':return e.v;
  case 'name':{const v=m.get(e.name);if(typeof v!=='bigint')throw new Other();return v}
  case 'logic':return e.op==='and'?value(e.a,m)&&value(e.b,m):value(e.a,m)||value(e.b,m);
  case 'binary':{
   const a=value(e.a,m),b=value(e.b,m);
   switch(e.op){
    case '+':return a+b;case '-':return a-b;case '*':return a*b;
    case '/':if(!b)throw new Other();return a/b;case '%':if(!b)throw new Other();return a%b;
    case '<':return a<b;case '<=':return a<=b;case '>':return a>b;case '>=':return a>=b;case '==':return a===b;case '!=':return a!==b;
   }
  }
 }
 throw new Other();
}
function run(b,m){for(const s of b){
 if(s.k==='let'||s.k==='var'||s.k==='set'){const v=value(s.e,m);if(typeof v!=='bigint')throw new Other();m.set(s.name,v)}
 else if(s.k==='if')run(value(s.e,m)?s.yes:s.no,m);
 else throw new Other();
}}
const text=e=>e.k==='num'?(e.v<0n?'(0 - '+-e.v+')':String(e.v)):e.k==='name'?e.name:e.k==='logic'?'('+text(e.a)+' '+e.op+' '+text(e.b)+')':'('+text(e.a)+' '+e.op+' '+text(e.b)+')';
const bare=e=>text(e).replace(/^\((.*)\)$/,'$1');
const names=(e,out=new Set())=>{if(e&&typeof e==='object'){if(e.k==='name')out.add(e.name);for(const x of Array.isArray(e)?e:Object.values(e))if(x&&typeof x==='object')names(x,out)}return out};
const writes=(b,out=new Set())=>{for(const s of b){if(s.k==='set')out.add(s.name);if(s.k==='if'){writes(s.yes,out);writes(s.no,out)}}return out};
// All comparisons of a test, and whether it is only one.
const parts=e=>e.k==='logic'?[...parts(e.a),...parts(e.b)]:e.k==='binary'&&over[e.op]?[e]:(()=>{throw new Other()})();
const holds=(p,m)=>p.every(c=>value(c.e,m));
/* The loop of f, if all else is plain: numbers and one loop outside of all others. */
function shape(f,source){
 const at=f.body.findIndex(s=>s.k==='while');if(at<0||f.params.length>3||!f.params.length)return null;
 const s=f.body[at];if(f.params.some(p=>p.type!=='int')||s.keeps?.length||s.decreases||s.parallel)return null;
 const own=f.body.slice(0,at),lines=source.split('\n'),i=(s.self||s.line)-1,head=/^(\s*)while (.*):\s*$/.exec(lines[i]||'');
 if(!head||own.some(x=>!['let','var','set'].includes(x.k)))return null;
 let end=i+1;while(end<lines.length&&(!lines[end].trim()||lines[end].match(/^\s*/)[0].length>head[1].length))end++;
 while(end>i+1&&!lines[end-1].trim())end--;
 return {s,own,after:f.body.slice(at+1),lines,i,end,pad:head[1],test:head[2],body:lines.slice(i+1,end)};
}
const cache=new WeakMap();
function settle(f,source,{R,limits}){
 if(cache.has(f))return cache.get(f);cache.set(f,null);
 let r=null;try{r=settle_(f,source,R,limits)}catch(e){if(!(e instanceof Other)&&!e?.diagnostic)throw e}
 cache.set(f,r);return r;
}
function settle_(f,source,R,limits){
 const L=shape(f,source);if(!L)return null;
 const {s,own}=L,ps=f.params.map(p=>p.name),needs=(f.requires||[]).map(r=>r.e),start=xs=>{const m=new Map(ps.map((p,i)=>[p,xs[i]]));if(!needs.every(e=>value(e,m)))return null;run(own,m);return m};
 const vars=[...new Set([...ps,...own.map(x=>x.name)])],kept=[...writes(s.body)].filter(x=>vars.includes(x)),used=vars.filter(v=>kept.includes(v)||names(s.e).has(v)||names(s.body).has(v));
 if(used.length>4)return null;
 const inside=m=>new Map(used.map(v=>[v,m.get(v)]));
 // Runs from many starts. Each ends or goes on.
 const starts=[],few=ps.length===1?[...Array(121)].map((_,i)=>[BigInt(i-60)]).concat([100n,1000n,65537n,-100n,-1000n,-65537n].map(x=>[x])):ps.length===2?[...Array(169)].map((_,i)=>[BigInt(i%13-6),BigInt((i/13|0)-6)]):[...Array(343)].map((_,i)=>[BigInt(i%7-3),BigInt((i/7|0)%7-3),BigInt((i/49|0)-3)]);
 const states=[];
 for(const xs of few){
  const m=start(xs);if(!m)continue;const path=[];let ends=false,cut=true;
  for(let t=0;t<500;t++){
   if(!value(s.e,m)){ends=true;cut=false;break}
   if([...m.values()].some(v=>v>big||v<-big)){cut=false;break}
   path.push(inside(m));if(t<24)states.push(path.at(-1));run(s.body,m);
  }
  // A long run from a large input tells nothing, and nothing depends on it: the proof covers it.
  if(!cut||xs.every(x=>x<=60n&&x>=-60n))starts.push({xs,path,ends});
 }
 const lost=starts.filter(x=>!x.ends);if(!lost.length)return null;
 // More states than runs come to, so that what is guessed holds by itself.
 let seed=7;const next=k=>{seed=seed*48271%2147483647;return seed%k},pool=[-900n,-41n,-7n,-3n,-2n,-1n,0n,1n,2n,3n,4n,8n,50n,1001n];
 for(let i=0;i<4000;i++)states.push(new Map(used.map(v=>[v,pool[next(pool.length)]])));
 const all=[];for(const m of states){let on;try{on=value(s.e,m)}catch(e){if(!(e instanceof Other))throw e;continue}const to=new Map(m);if(on)try{run(s.body,to)}catch(e){if(!(e instanceof Other))throw e;on=false}all.push({m,on,to})}
 // Conditions to build traps from: which side of a comparison, and signs.
 const atom=(a,op,b)=>{const e={k:'binary',op,a,b};return {e,say:bare(e)}},num=v=>({k:'num',v}),name=v=>({k:'name',name:v}),tests=parts(s.e);
 const sides=tests.flatMap(c=>c.op==='=='?[]:[atom(c.a,'<',c.b),atom(c.a,'>',c.b)]),signs=used.flatMap(v=>[atom(name(v),'>=',num(1n)),atom(name(v),'<=',num(-1n)),atom(name(v),'>=',num(0n)),atom(name(v),'<=',num(0n))]);
 const atoms=[...sides,...signs],yes=atoms.map(c=>all.map(x=>value(c.e,x.m))),later=atoms.map(c=>all.map(x=>x.on&&value(c.e,x.to)));
 const guesses=[],three=atoms.length<=16,trial=q=>{
  let n=0;for(let i=0;i<all.length;i++){let a=true;for(const k of q)if(!yes[k][i]){a=false;break}if(!a)continue;if(!all[i].on)return;for(const k of q)if(!later[k][i])return;n++}
  if(n>=5)guesses.push({p:q.map(k=>atoms[k]),n,size:q.length});
 };
 for(let a=0;a<atoms.length;a++){trial([a]);for(let b=a+1;b<atoms.length;b++){trial([a,b]);if(three)for(let c=b+1;c<atoms.length;c++)trial([a,b,c])}}
 for(const g of guesses)g.hits=new Set(lost.flatMap((x,i)=>x.path.some(m=>holds(g.p,m))?[i]:[]));
 // Only what the prover confirms is a trap.
 const kind=R.decl?v=>'int':null,trap=g=>{
  const head='nohalt def trap('+used.map((v,i)=>'in_'+i+': int').join(', ')+') -> int:',sub=t=>t;
  const src=[head,...used.map((v,i)=>'    require '+v)].slice(0,1);
  const first=e=>e.k==='name'?name('in_'+used.indexOf(e.name)):e.k==='binary'?{...e,a:first(e.a),b:first(e.b)}:e;
  for(const c of g.p)src.push('    require '+bare(first(c.e)));
  for(const [i,v] of used.entries())src.push('    '+(kept.includes(v)?'var ':'let ')+v+' = in_'+i);
  src.push('    while '+L.test+':',...L.body.map(l=>l.trim()?'    '+l.slice(L.pad.length):l),'    return 0');
  try{return R.check(src.join('\n')+'\n').ok}catch(e){if(!e?.diagnostic)throw e;return false}
 };
 const traps=[];let left=new Set(lost.keys()),tries=0;
 while(left.size){
  const score=g=>{let n=0;for(const i of left)if(g.hits.has(i))n++;return n};
  const best=guesses.filter(g=>!g.no).map(g=>[score(g),g]).filter(x=>x[0]).sort((a,b)=>b[0]-a[0]||b[1].n-a[1].n||a[1].size-b[1].size)[0]?.[1];
  if(!best||tries++>=12)return null;best.no=true;
  if(!trap(best))continue;traps.push(best);left=new Set([...left].filter(i=>!best.hits.has(i)));
 }
 // Each run ends or comes to a trap within a limit. One loop per side of x != y, one after the other.
 const free=side=>{   // what still has to be false on this side, as a test
  const out=[];for(const g of traps){let gone=false;const rest=[];for(const c of g.p){const i=sides.indexOf(c);if(side!==undefined&&i>=0){if(i!==side)gone=true}else rest.push(bare({...c.e,op:over[c.e.op]}))}
   if(gone)continue;if(!rest.length)return null;out.push(rest.length>1?'('+rest.join(' or ')+')':rest[0])}
  return out;
 };
 const single=tests.length===1&&tests[0].op==='!=',lines=L.lines,nl=lines.findIndex((l,i)=>i>=f.line&&/^\S/.test(l)),own_=lines.slice(0,nl<0?undefined:nl);
 const program=(when,order)=>{
  const out=own_.slice(),loops=[];
  if(!single)loops.push(L.pad+'while '+['('+L.test+')',...free()].join(' and ')+':',...L.body);
  else{
   for(const k of order){
    if(typeof k==='string'){loops.push(L.pad+'while '+k+':',...L.body);continue}
    const t=free(k);if(t)loops.push(L.pad+'while '+[sides[k].say,...t].join(' and ')+':',...L.body);
   }
   loops.push(L.pad+'assert '+[bare({...tests[0],op:'=='}),...traps.map(g=>g.p.length>1?'('+g.p.map(c=>c.say).join(' and ')+')':g.p[0].say)].join(' or '));
  }
  out.splice(L.i,L.end-L.i,...loops);if(when)out.splice(f.line,0,...when.map(w=>'    require '+w));
  return out.join('\n')+'\n';
 };
 // The parts that runs go through before the trap, by side and by what the trap still wants: x < y with y >= 0, then x > y with y >= 0.
 const more=[...new Set(traps.flatMap(g=>g.p.filter(c=>!sides.includes(c))))],stages=from=>{
  if(more.length>3)return null;let long=[];const seen=[];
  for(const x of starts){
   if(!from(x.xs[0]))continue;const list=[];
   for(const m of x.path){if(traps.some(g=>holds(g.p,m)))break;const at=[sides[value(sides[0].e,m)?0:1].say,...more.map(c=>value(c.e,m)?c.say:bare({...c.e,op:over[c.e.op]}))].join(' and ');if(list.at(-1)!==at)list.push(at);if(list.length>6)return null}
   seen.push(list);if(list.length>long.length)long=list;
  }
  return seen.every(l=>{let i=0;for(const s of long)if(s===l[i])i++;return i===l.length})?long:null;
 };
 const bound=(when,from=()=>true)=>{
  const own=single&&stages(from);
  for(const order of single?[[0,1],[1,0],...(own?[own]:[]),[0,1,0],[1,0,1]]:[[]]){
   try{
    const src=program(when,order);if(single&&!R.check(src).ok)continue;
    const fns=R.compile(src),find=n=>fns.find(g=>g.name===n),g=find(f.name),r=limits(g,find,R.decl);return {when:when&&when.join(' and '),r,g};
   }catch(e){if(!e?.diagnostic&&!/^No limit|limit/.test(e.message))throw e}
  }
  return null;
 };
 let cases=null,between=null;const whole=bound(null);if(whole)cases=[whole];
 // By the sign of the input. What is between was run.
 else if(ps.length===1)for(const k of [1n,16n]){const n=ps[0],up=bound([n+' >= '+k],x=>x>=k),down=up&&bound([n+' <= 0 - '+k],x=>x<=-k);if(down){cases=[up,down];between=k;break}}
 if(!cases)return null;
 return {line:s.self||s.line,traps:traps.map(g=>g.p.map(c=>c.say).join(' and ')),cases,between,inputs:ps};
}
return {settle};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Fate;
