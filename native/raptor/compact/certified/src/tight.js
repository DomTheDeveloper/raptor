'use strict';
/* A second version of a program for inputs of ordinary size.

   An int has no limit, so the machine has to watch for overflow in every step. But if the
   inputs are at most 2^31 - 1, a limit for everything else often follows: for a sum from
   the number of trips and from what one trip can add. This file writes such a range at the
   inputs and lets smart.js find the others. Functions that the program calls itself get the
   ranges that their callers use.

   One test at the start then takes the place of all later ones. Larger inputs still take
   the path with tests, and the largest the one with long numbers.

   Nothing here is trusted. The checker proves every range again, or the version is dropped. */
const R=require('./engine.js'),Smart=require('./smart.js');
const sizes=[(1n<<31n)-1n,(1n<<20n)-1n],MIN=-(1n<<63n),MAX=(1n<<63n)-1n;
const quiet=source=>source.split('\n').map(s=>s.replace(/^(?:halt|nohalt|mayhalt|somehalt|splithalt)(\s+def\b)/,(m,d)=>d.trimStart()).replace(/^(def\b[^#]*\S)\s+when\b[^#]*:(\s*(?:#.*)?)$/,'$1:$2')).join('\n');
// The halting machine is never asked: the search in smart.js does not take its word either.
const compiled=(text,more={})=>{try{return R.compile(text,{optimize:false,smart:false,machine:false,...more})}catch(e){if(!e?.diagnostic)throw e;return null}};
const each=(x,f)=>{if(Array.isArray(x))x.forEach(y=>each(y,f));else if(x&&typeof x==='object'){f(x);for(const y of Object.values(x))if(y&&typeof y==='object')each(y,f)}};
const calls=f=>{let n=0;each(f.body,x=>{if(x.k==='call'&&x.name===f.name)n++});return n};
const low=(a,b)=>a===null||b===null?null:a<b?a:b,high=(a,b)=>a===null||b===null?null:a>b?a:b;
const join=(a,b)=>a?[low(a[0],b[0]),high(a[1],b[1])]:b;
// The range of an expression from those of its names. null is no limit.
function range(e,at,results){
 const none=[null,null],go=x=>range(x,at,results);
 if(e.k==='num')return [e.v,e.v];
 if(e.k==='name')return at.get(e.name)||none;
 if(e.k==='index'||e.k==='part')return at.get(e.name)||none;
 if(e.k==='call'){
  if(e.name==='min'||e.name==='max'){const [a,b]=e.args.map(go),pick=e.name==='min';return pick?[low(a[0],b[0]),a[1]===null?b[1]:b[1]===null?a[1]:low(a[1],b[1])]:[a[0]===null?b[0]:b[0]===null?a[0]:high(a[0],b[0]),high(a[1],b[1])]}
  return results.get(e.name)||none;
 }
 if(e.k!=='binary')return e.k==='logic'?[0n,1n]:none;
 const a=go(e.a),b=go(e.b),all=[...a,...b].every(x=>x!==null);
 switch(e.op){
  case '+':return [a[0]===null||b[0]===null?null:a[0]+b[0],a[1]===null||b[1]===null?null:a[1]+b[1]];
  case '-':return [a[0]===null||b[1]===null?null:a[0]-b[1],a[1]===null||b[0]===null?null:a[1]-b[0]];
  case '*':{if(!all)return none;const xs=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [xs.reduce(low),xs.reduce(high)]}
  case '%':{if(b[0]===null||b[1]===null)return a[0]!==null&&a[0]>=0n?[0n,a[1]]:none;const m=high(-b[0],b[1])-1n;return [a[0]!==null&&a[0]>=0n?0n:-m,a[1]!==null&&a[1]<=0n?0n:a[0]!==null&&a[0]>=0n&&a[1]!==null?low(a[1],m):m]}
  case '/':{if(b[0]!==null&&b[0]>=1n&&a[0]!==null&&a[1]!==null)return [low(a[0],a[0]/b[0]),high(a[1]/b[0],0n)];return none}
  default:return [0n,1n];
 }
}
/* Write ranges into the header of a function. want gives them by the name of the input.
   Returns the line, or null if one has no place there. */
function header(line,want,params){
 const at=line.indexOf('(');if(at<0)return null;
 // Split only the outer parameter list. Constructors and length expressions
 // can have parentheses of their own, and the result type can too.
 const parts=[];let start=at+1,end=start,depth=0;
 for(;end<line.length;end++){
  const c=line[end];
  if(!depth&&c===')')break;
  if(!depth&&c===','){parts.push(line.slice(start,end));start=end+1}
  else if('([{'.includes(c))depth++;
  else if(')]}'.includes(c))depth--;
 }
 if(end===line.length)return null;
 parts.push(line.slice(start,end));
 const out=parts.map(p=>{
  // Narrow the checked shape of a named type in this speculative copy.
  // Preserve the source declaration and all other uses of that name.
  const slot=/^(\s*(\w+)\s*:\s*)/.exec(p);
  if(slot&&want.has(slot[2])){
   const arg=params.find(x=>x.name===slot[2]);
   if(arg?.writtenType&&arg.declaration)p=slot[1]+arg.declaration;
  }
  const m=/^(\s*)(\w+)(\s*:\s*)(nonzero\s+)?int\s*((?:\[[^\].]*\]\s*)*)$/.exec(p),r=m&&want.get(m[2]);if(!r)return p;
  // The range of an array is that of its elements, as in int[-5..5][100].
  want.delete(m[2]);return m[1]+m[2]+m[3]+(m[4]&&r[0]<=0n&&r[1]>=0n?'nonzero ':'')+'int['+r[0]+'..'+r[1]+']'+m[5];
 });
 return want.size?null:line.slice(0,at+1)+out.join(',')+line.slice(end);
}
const lines=text=>text.split('\n');
// What the search has to know about the program. It can go to another thread.
const facts=fns=>{const pick=(x,ks)=>Object.fromEntries(ks.filter(k=>k in x).map(k=>[k,x[k]])),main=fns.at(-1);
 return {many:fns.length,promised:R.promised(fns),main:{line:main.line,params:main.params.map(p=>({...pick(p,['name','type','declaration','writtenType','floor','ceiling','domain','nonzero','changed','keeps']),cells:!!p.cells}))}}};
// The program with inputs from 0 (or from their own floor) to most.
function begin(source,most,{main}){
 const text=quiet(R.claimed(source).source.replace(/\r\n/g,'\n')),want=new Map();
 for(const p of main.params){
  // What a function puts into an array may leave the range that the elements had.
  if(p.type!=='int'){if(p.type.startsWith('int[')&&!p.cells&&(!p.changed||p.keeps))want.set(p.name,[-most,most]);continue}
  const lo=high(p.domain?.[0]??MIN,p.floor??MIN),hi=low(p.domain?.[1]??MAX,p.ceiling??MAX);
  if(p.domain||hi<most)continue;   // its own range is small enough, or written in another way
  want.set(p.name,[high(lo,p.nonzero?1n:0n),most]);
 }
 if(!want.size&&!main.params.some(p=>p.domain||p.cells))return null;
 const rows=lines(text),top=header(rows[main.line-1],want,main.params);if(top===null)return null;rows[main.line-1]=top;
 return rows.join('\n');
}
// The same with ranges for the functions that it calls, and for all that they keep.
function search(source,most,known_){
 const {many,promised}=known_,compile=(text,more)=>compiled(text,{promised,...more});let now=begin(source,most,known_);if(now===null)return null;
 // What do the callers pass? Their own ranges come from the prover, one round for each level of calls.
 const known=new Map();let last=null;   // the program as it is now, compiled
 const spanned=text=>{const spans=new Map(),got=compile(text,{spans});return got&&{text,got,spans}};
 for(let round=0;many>1&&round<many+1;round++){
  last??=spanned(now);if(!last)return null;const {got,spans}=last;
  const results=new Map(got.map(f=>[f.name,f.domain||spans.get(f.name)?.get('return')||[null,null]])),use=new Map();
  for(const f of got){
   const at=new Map();for(const p of f.params)if(p.type!=='int'){const d=p.type.startsWith('text')?[0n,255n]:p.cells?.domain;if(d)at.set(p.name,d)}else at.set(p.name,[p.domain?.[0]??null,p.domain?.[1]??null].map((x,i)=>{const y=i?p.ceiling:p.floor;return x===null?y??null:y==null?x:i?low(x,y):high(x,y)}));
   const seen=new Map();each(f.body,s=>{if(['let','var','array','for'].includes(s.k)&&s.name){const r=spans.get(f.name)?.get(s.of||s.name+'@'+s.line)||[null,null],d=s.cells?.domain||s.domain;seen.set(s.name,join(seen.get(s.name),d?[r[0]===null?d[0]:high(r[0],d[0]),r[1]===null?d[1]:low(r[1],d[1])]:r))}});
   for(const [n,r] of seen)at.set(n,r);
   each(f.body,e=>{if(e.k!=='call'||e.name===f.name)return;const g=got.find(g=>g.name===e.name);if(!g||g===got.at(-1))return;
    e.args.forEach((a,i)=>{const p=g.params[i],key=g.name+' '+p.name;if(!p.type.startsWith('text'))use.set(key,join(use.get(key),range(a,at,results)))})});
  }
  let changed=false;const next=lines(now),heads=[];
  for(const g of got.slice(0,-1)){
   const mine=new Map();
   for(const p of g.params){const r=use.get(g.name+' '+p.name);if(!p.type.startsWith('text')&&!p.domain&&!p.cells&&(!p.changed||p.keeps)&&r&&r[0]!==null&&r[1]!==null&&r[0]>=MIN&&r[1]<=MAX&&!known.has(g.name+' '+p.name)){
     let [a,b]=r;if(p.floor!=null)a=high(a,p.floor);if(p.nonzero&&a===0n)a=1n;if(a<=b)mine.set(p.name,[a,b])}}
   if(!mine.size)continue;
   for(const n of mine.keys())known.set(g.name+' '+n,1);
   const head=header(next[g.line-1],mine,g.params);if(head!==null)heads.push([g.line-1,head]);
  }
  if(!heads.length)break;
  // A function that calls itself may leave the range of its first call. Then it stays as it was.
  const all=next.slice();for(const [i,h] of heads)all[i]=h;
  const whole=spanned(all.join('\n'));if(whole){now=all.join('\n');last=whole;continue}
  last=null;
  if(heads.length>1)for(const [i,h] of heads){const old=next[i];next[i]=h;if(compile(next.join('\n')))changed=true;else next[i]=old}
  if(!changed)break;now=next.join('\n');
 }
 const r=Smart.find(now,{effort:60000,promised,first:last});return r.error?null:r;
}
// The program for inputs up to most, compiled, or null.
function narrow(source,most,known){
 const found=search(source,most,known);if(found===null)return null;
 const spans=new Map(),done=compiled(found.source,{promised:found.promised,optimize:true,spans,effort:60000});if(!done)return null;
 // One end of a range helps as well: a number that is never negative divides faster.
 // And the checker may see tighter ranges than the ones that are written.
 for(const f of done)each(f.body,s=>{if(['let','var'].includes(s.k)&&s.name){const x=spans.get(f.name)?.get(s.of||s.name+'@'+s.line);if(x){s.low=x[0]??undefined;s.high=x[1]??undefined}}});
 return done;
}
// Is there an input that the search would give a smaller range?
const sized=(source,functions)=>{const known=facts(functions);return begin(source,sizes[0],known)!==begin(source,sizes[1],known)};
/* The version for ordinary inputs, as functions for fast.js, or null. count says how many
   tests the machine code of a version still needs. ahead can start the search for the smaller
   size in a second thread. */
function tight(source,functions,count,ahead){
 const main=functions.at(-1);
 if(!main.params.length||functions.some(f=>f.unit||f.maybe||f.resources?.groups||f.externalIO))return null;
 let best=null,fewest=count(functions);if(fewest===null)return null;
 const start=fewest;
 // Inputs that are small already give the same program for every size.
 const known=facts(functions),first=begin(source,sizes[0],known);if(first===null)return null;
 const list=begin(source,sizes[1],known)===first?[sizes[0]]:sizes,other=list.length>1?ahead?.({narrow:sizes[1],known}):null;
 const narrow_=most=>{const found=most===sizes[1]&&other?.wait();return found?found.functions:narrow(source,most,known)};
 try{for(const most of list){
  // The smaller size is worth a second search only if the larger one left most tests in place.
  if(best&&fewest*2<=start||!fewest)break;
  const fns=narrow_(most);if(!fns||fns.length!==functions.length)continue;
  /* A program that counts its steps goes on doing so, at the same places. If the smaller inputs
     show that a function halts, its calls to itself may have become a loop, and that counts other
     steps. Such a version is only for a run without a step limit. */
  let moved=false;
  for(const f of fns){const g=functions.find(g=>g.name===f.name);if(g.service&&calls(g)!==calls(f))moved=true;f.service=g.service;f.deep=g.deep}
  const n=count(fns);if(n!==null&&n<fewest){fewest=n;best={functions:fns,most,moved}}
 }}finally{other?.stop()}
 return best;
}
module.exports={tight,narrow,sized};
