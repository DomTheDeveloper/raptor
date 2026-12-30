/* Smart ints. For each integer that a program keeps, find the smallest and the
   largest value it can ever have, and so the space that it needs.

   1. The prover computes the tightest limits that it can prove (relations.js).
   2. Runs on many inputs show which values are really reached.
   3. Where the two meet, the range is exact: nothing goes past it, and an input
      reaches it. Where they do not meet, the limit is proved but may be too wide.
   4. The ranges are written into the program, as if the programmer had written
      int[0..4950], and the ordinary checker has to accept that program.

   So nothing here is trusted. A wrong range is refused in step 4, and then it is
   widened or left out. */
const Smart=(()=>{
'use strict';
const node=typeof module!=='undefined'&&module.exports;
const R=node?require('./engine.js'):Raptor,VM=node?require('./vm.js'):ExactVM;
const kept=new Map();
const width=n=>n<=0n?0:n.toString(2).length;
const bits=(lo,hi)=>lo>=0n?Math.max(1,width(hi)):1+Math.max(width(-lo-1n),width(hi));
// The smallest number type of the machine that holds lo..hi, or null.
function store(lo,hi){for(const w of [8n,16n,32n,64n]){if(lo>=0n&&hi<1n<<w)return 'u'+w;if(lo>=-(1n<<w-1n)&&hi<1n<<w-1n)return 'i'+w}return null}
// The program without the insides of its strings and comments, every character in its place.
const bare=source=>source.replace(/"(?:[^"\\\n]|\\.)*"|#[^\n]*/g,m=>' '.repeat(m.length));
const word=/\bsmart(?=[ \t]+[A-Za-z_])/g;
const asks=source=>source.includes('smart')&&bare(source).search(word)>=0;
function plain(source){
 let out='',at=0;for(const m of bare(source).matchAll(/\bsmart[ \t]+(?=int\b)/g)){out+=source.slice(at,m.index);at=m.index+m[0].length}
 return out+source.slice(at);
}
// Range analysis can ignore explicit partial-termination claims. Removing
// the qualifier would turn them into total functions under the default def.
// Only the temporary analysis input changes. The compiler checks the original
// claims again on the program with the inferred ranges.
const quiet=source=>source.split('\n').map(line=>line
  .replace(/^(?:nohalt|somehalt|splithalt)(?=\s+def\b)/,'mayhalt')
  .replace(/^(mayhalt\s+def\b[^#]*\S)\s+when\b[^#]*:(\s*(?:#.*)?)$/,'$1:$2')
).join('\n');
/* The places in the text where a range can stand. put writes one there. */
function places(lines){
 const out=[];let fn=null;
 lines.forEach((text,i)=>{
  const line=i+1,code=bare(text),asked=/\bsmart[ \t]+int\b/.test(code);let m;
  const add=(kind,name,from,to,make)=>out.push({kind,name,line,fn,asked,key:kind==='result'?'return':name+'@'+line,put:(s,r)=>(r.list?s.slice(0,from).replace(/(?:let|var)(?=\s+\w+$)/,'list'):s.slice(0,from))+make(r)+s.slice(to)});
  const range=r=>'int['+r[0]+'..'+r[1]+']',src=plain(code);
  if(m=/^(?:\w+\s+)?def\s+(\w+)/.exec(src)){
   fn=m[1];
   if(!/^nohalt\b/.test(src)&&(m=/^(.*->\s*)int(?=\s*(?:when\b.*)?:\s*$)/.exec(src)))add('result',fn,m[1].length,m[0].length,range);
   return;
  }
  if(!fn)return;
  // Retain the original bound (including comparison and constant expression).
  if(m=/^(\s+(?:let|var|list)\s+(\w+)\s*:\s*)int(?=\s*\[[^.\]]+\]\s*=)/.exec(src))add('array',m[2],m[1].length,m[0].length,range);
  else if(m=/^(\s+(?:let|var)\s+(\w+)\s*:\s*)int(?=\s*[-+*\/%]?=(?!=))/.exec(src))add('int',m[2],m[1].length,m[0].length,range);
  else if(m=/^(\s+(?:let|var)\s+(\w+))(?=\s*[-+*\/%]?=(?!=))/.exec(src))add('int',m[2],m[1].length,m[1].length,(r,n)=>': '+range(r)+(r.size?(r.list?'[':'[=')+r.size+']':''));
  else if(m=/^(\s+)int(?=\s+(\w+)\s*[-+*\/%]?=(?!=))/.exec(src))add('int',m[2],m[1].length,m[0].length,range);
  // This is only a candidate. An assignment may instead update a local
  // or an argument, so wait for the checked AST before inserting "var".
  else if(!asked&&(m=/^(\s+)([A-Za-z_]\w*)(?=\s*=(?!=))/.exec(src))){
   const name=m[2];add('int',name,m[1].length,m[0].length,r=>'var '+name+': '+range(r));
   out.at(-1).implicit=true;
  }
 });
 return out;
}
const each=(x,f)=>{if(Array.isArray(x))x.forEach(y=>each(y,f));else if(x&&typeof x==='object'){f(x);for(const y of Object.values(x))if(y&&typeof y==='object')each(y,f)}};
/* Inputs that are likely to reach the ends: the limits of each input, the values
   next to them, the numbers in the program, and a few in between. */
function* inputs(f,most){
 const near=new Set([0n,1n,2n,3n,5n,10n]);
 each(f.body,x=>{if(x.k==='num'&&x.v<1n<<70n&&x.v>-(1n<<70n)&&near.size<40)for(const d of [0n,1n,-1n])near.add(x.v+d)});
 const pools=f.params.map(p=>{
  if(p.type==='int'){
   const lo=p.floor??p.domain?.[0]??-1000n,hi=p.ceiling??p.domain?.[1]??1000n,fits=v=>v>=lo&&v<=hi;
   return [...new Set([hi,lo,hi-1n,lo+1n,(lo+hi)/2n,...near,hi-2n,lo+2n,hi-hi/3n,...[...near].map(v=>-v)])].filter(fits);
  }
  const text=p.type.startsWith('text'),cap=Math.min(Number(/\d+/.exec(p.type)?.[0]??50),2000),[lo,hi]=text?[0n,255n]:p.cells?.domain??[-1000n,1000n];
  const fills=[()=>hi,()=>lo,i=>i%2?lo:hi,i=>i%2?hi:lo,i=>lo+BigInt(i)*7919n%(hi-lo+1n),i=>lo+BigInt(i)%(hi-lo+1n),i=>i?lo:hi];
  return (p.exact?[p.exact]:[cap,0,1,2,Math.min(cap,5)]).flatMap(n=>fills.map(g=>{let xs;return ()=>xs??=Array.from({length:n},(_,i)=>g(i))}));   // made when a run needs it
 });
 // The first values of every input together, then one input moved at a time.
 const out=[],seen=new Set(),put=pick=>{const key=pick.join();if(!seen.has(key)&&out.length<most){seen.add(key);out.push(pick)}};
 const make=pick=>pick.map((k,i)=>{const x=pools[i][k];return typeof x==='function'?x():x});
 if(pools.some(p=>!p.length))return;
 for(let level=0;level<=12&&out.length<most;level++)(function go(i,left,pick){
  if(i===pools.length){if(!left)put(pick);return}
  for(let k=0;k<=Math.min(left,pools[i].length-1)&&out.length<most;k++)go(i+1,left-k,[...pick,k]);
 })(0,level,[]);
 for(let i=0;i<pools.length;i++)for(let k=0;k<pools[i].length;k++)for(const o of [0,1])put(pools.map((p,j)=>j===i?k:Math.min(o,p.length-1)));
 for(const pick of out)yield make(pick);
}
const say=x=>Array.isArray(x)?x.length>8?'['+x.slice(0,3).join(', ')+', ... '+x.length+' elements]':'['+x.join(', ')+']':String(x);
/* Run a function on many inputs. seen says what each place held, and for which input. */
function observe(fns,f,{runs,trips}){
 const seen=new Map();let left=trips;
 const note=(key,v,args)=>{const s=seen.get(key);if(!s)seen.set(key,{lo:v,hi:v,low:args,high:args});else{if(v<s.lo){s.lo=v;s.low=args}if(v>s.hi){s.hi=v;s.high=args}}};
 const go=(args,most)=>{
  const mine=new Map();let n=0,b=0;
  const put=(key,v)=>{const s=mine.get(key);if(!s)mine.set(key,[v,v]);else{if(v<s[0])s[0]=v;if(v>s[1])s[1]=v}};
  const r=VM.execute(fns,args,{trip:()=>++n>most,saw:(s,v,fn,stored)=>{if(s.k==='array'&&!stored)n+=s.blank?1:s.exact/50|0;if(fn===f&&typeof v==='bigint')put(s.of||s.name+'@'+s.line,v)},writeLine:()=>{},writeInt:()=>true,readByte:()=>b++<64?b*37%256:-1});
  left-=n+1;
  // What a run held before it was stopped counts as well. An input that is not admitted held nothing.
  if(r.code==='Invalid')return;
  for(const [k,[a,b]] of mine){note(k,a,args);note(k,b,args)}
  if(r.ok&&typeof r.value==='bigint')note('return',r.value,args);
 };
 for(const args of inputs(f,runs)){if(left<=0)break;go(args,Math.min(left,Math.max(2000,trips/4|0)))}
 return {seen,go};
}
// Can every input be tried, in few steps?
function every(f,fns){
 let n=1n;for(const p of f.params){const lo=p.floor??p.domain?.[0],hi=p.ceiling??p.domain?.[1];if(p.type!=='int'||lo==null||hi==null)return false;n*=hi-lo+1n;if(n>1000n)return false}
 let left=20000;
 const go=(i,args)=>{
  if(left<=0)return;
  if(i===f.params.length){left--;VM.execute(fns,args,{trip:()=>--left<=0,writeLine:()=>{},writeInt:()=>true,readByte:()=>-1});return}
  const p=f.params[i];for(let v=p.floor??p.domain[0];v<=(p.ceiling??p.domain[1]);v++)go(i+1,[...args,v]);
 };
 go(0,[]);return left>0;
}
/* options.deep: also ask the halting machine, and look for exact ends.
   Returns the program with its ranges, and what is known about each place. */
// Claims about time and space do not matter here. They are put back at the end.
const Prices=()=>typeof module!=='undefined'&&module.exports?require('./cost.js'):Cost;
function find(source,options={}){
 const deep=!!options.deep,effort=options.effort,promised=options.promised,key=(deep?'deep\n':'quick\n')+(effort||'')+'\n'+(promised?JSON.stringify([...promised],(k,v)=>typeof v==='bigint'?String(v):v):'')+'\n'+source;
 if(kept.has(key))return kept.get(key);
 const {source:text,claims}=R.claimed(source),r=solve(text,deep,effort,promised,options.first);if(claims.length)r.source=Prices().restore(r.source,claims);if(kept.size>=64)kept.delete(kept.keys().next().value);kept.set(key,r);return r;
}
// first: what the checker said about this very text already, if somebody asked it with at least this effort.
function solve(source,deep,effort,promised,known){
 source=source.replace(/\r\n/g,'\n');
 const base=plain(source),lines=base.split('\n'),all=places(source.split('\n'));
 const none={source:base,vars:[],changed:false};
 // The word needs a place where the compiler can write a range.
 for(const [i,text] of bare(source).split('\n').entries()){
  const n=[...text.matchAll(word)].length;if(!n)continue;
  if(!/\bsmart[ \t]+int\b/.test(text))return {...none,error:{diagnostic:true,ok:false,code:'Type',line:i+1,message:'Write smart int. The other number types have a range already.'}};
  const p=all.find(p=>p.line===i+1&&p.asked);
  if(!p||n>1||p.kind==='result'&&/\bsmart\b/.test(text.slice(0,text.lastIndexOf('->'))))return {...none,error:{diagnostic:true,ok:false,code:'Type',line:i+1,message:'smart int is for a number that the function computes itself. '+(/^\w*\s*def\b|^def\b/.test(text)?'The caller chooses an input, so write its range, such as n: int[0..1000].':'Write a range here, such as int[0..1000].')}};
 }
 const attempt=(text,more={})=>{const spans=new Map();try{return {fns:R.compile(quiet(text),{optimize:false,smart:false,spans,promised,effort:deep?2000000:effort||300000,...effort?{machine:false}:{},...more}),spans}}catch(e){if(!e?.diagnostic)throw e;return {error:e,spans}}};
 const first=known&&known.text===quiet(base)?{fns:known.got,spans:known.spans}:attempt(base);promised=first.fns?R.promised(first.fns):promised||first.error.took;
 if(first.error&&!asks(source))return {...none,error:first.error};
 if(first.error&&!first.spans.size)return {...none,error:first.error};
 // Which places hold an integer without a range?
 const fns=first.fns||[],decls=new Map();
 for(const f of fns)each(f.body,s=>{if(['let','var','array','for'].includes(s.k)&&s.name)decls.set(f.name+' '+(s.of||s.name+'@'+s.line),s)});
 const free=all.filter(p=>{
  if(p.kind==='result'){const f=fns.find(f=>f.name===p.name);return !f||f.type==='int'&&!f.maybe&&!f.domain&&!f.bool&&!f.result&&(deep||p.asked||f!==fns.at(-1))}
  const d=decls.get(p.fn+' '+p.key);
  if(p.implicit&&(first.error||!d||d.k!=='var'||!d.inferred||d.type!=='int'||
     d.declaration!=='int'||d.name!==p.name||d.line!==p.line||d.nonzero||d.flow||d.wraps))return false;
  if(first.error)return true;
  if(!d||d.domain||d.cells||d.bool||d.record||d.num)return false;
  if(d.k==='array'){if(p.kind!=='array')p.size=d.exact;p.kind='array';
   // Something that can have fewer elements is a list. A comprehension over range often has all of them.
   p.list=!!d.blank&&p.size&&decls.has(p.fn+' $len_'+p.name+'@'+p.line)&&!/\bin\s+range\(/.test(lines[p.line-1])}
  return true;
 });
 const cells=[];
 for(const p of free){
  const r=first.spans.get(p.fn)?.get(p.key),d=fns.find(f=>f.name===p.fn)?.layout?.find(x=>x.name===p.name&&x.line===p.line);
  const near=(a,b,side)=>a==null?b??null:b==null?a:side?(a<b?a:b):a>b?a:b;
  cells.push({...p,lo:near(r?.[0],d?.lo!=null?BigInt(d.lo):null,0),hi:near(r?.[1],d?.hi!=null?BigInt(d.hi):null,1),tries:0});
 }
 const byKey=(key,line)=>cells.find(c=>c.key===key||c.kind==='result'&&key==='return:'+c.name);
 // Watch the runs of each function.
 const watch=new Map();
 // To choose the storage, a proved limit is enough. Runs then only help where one is missing.
 if(deep||cells.some(c=>c.lo===null||c.hi===null||effort&&c.lo<0n))for(const f of fns){
  let own;try{own=f===fns.at(-1)?fns:R.compile(quiet(base),{optimize:false,smart:false,entry:f.name})}catch(e){if(!e?.diagnostic)throw e;continue}
  watch.set(f.name,observe(own,own.at(-1),deep?{runs:300,trips:400000}:{runs:40,trips:20000}));
 }
 const seen=c=>watch.get(c.fn)?.seen.get(c.key);
 for(const c of cells){const s=seen(c);if(s){if(c.lo===null){c.lo=s.lo;c.guess=true}if(c.hi===null){c.hi=s.hi;c.guess=true}}}
 // For machine code it only matters whether a word is enough, so ask that at once.
 if(effort)for(const c of cells)if(c.guess){const r=first.spans.get(c.fn)?.get(c.key);if(r?.[0]==null&&c.lo<0n)c.lo=-(1n<<63n);if(r?.[0]==null&&c.lo>0n)c.lo=0n;if(r?.[1]==null)c.hi=c.lo<0n?(1n<<63n)-1n:(1n<<64n)-1n;c.tries=9}
 // The runs were never negative: the sign may only be missing because the ranges were.
 if(effort)for(const c of cells)if(c.lo<0n&&!c.guess&&seen(c)?.lo>=0n){c.under=c.lo;c.lo=0n}
 /* The halting machine can prove more, one input at a time, and that takes long. It is
    asked if the program needs it anyway, or if all inputs together take few steps. */
 let machine=false;
 if(deep&&!first.error)try{R.compile(quiet(base),{optimize:false,smart:false,machine:false})}catch(e){if(!e?.diagnostic)throw e;machine=undefined}
 const tiny=deep&&fns.length&&every(fns.at(-1),fns);
 const text=(change=()=>null)=>{const out=[...lines];for(const c of cells){const r=change(c)||[c.lo,c.hi];if(!c.off&&r[0]!==null&&r[1]!==null)out[c.line-1]=c.put(out[c.line-1],Object.assign([...r],{size:c.size,list:c.list}))}return out.join('\n')};
 // Widen what the checker refuses, until it accepts everything that is left.
 let good=null,lost=false;
 for(let round=0;round<(machine===false?40:12);round++){
  const r=attempt(text(),{machine});
  // The program has to pass with the ordinary effort as well.
  if(!r.error&&deep)try{R.compile(quiet(text()),{optimize:false,smart:false})}catch(e){if(!e?.diagnostic)throw e;r.error=e}
  if(!r.error){
   good=r;
   // With all ranges known, the prover may see tighter ones.
   let tighter=false;const kinds=()=>cells.map(c=>c.lo===null||c.hi===null?null:store(c.lo,c.hi)).join(),before=kinds(),old=cells.map(c=>[c.lo,c.hi]);
   for(const c of cells)if(!c.off){const s=r.spans.get(c.fn)?.get(c.key);if(!s)continue;if(s[0]!==null&&c.lo!==null&&s[0]>c.lo&&!c.fixed){c.lo=s[0];tighter=true}if(s[1]!==null&&c.hi!==null&&s[1]<c.hi&&!c.fixed){c.hi=s[1];tighter=true}}
   if(!tighter)break;
   // The same storage: keep the ranges that the checker has just accepted.
   if(!deep&&before===kinds()&&!(effort&&cells.some(c=>c.off&&c.guess&&!c.again))){cells.forEach((c,i)=>[c.lo,c.hi]=old[i]);break}
   // What was too much before may hold with the tighter ranges.
   if(effort)for(const c of cells)if(c.off&&c.guess&&!c.again){c.off=false;c.again=true;c.tries=9}
   good=null;for(const c of cells)c.rounds=(c.rounds||0)+1;if(cells[0]?.rounds>(effort?1:4))for(const c of cells)c.fixed=true;
   continue;
  }
  const at=r.error.spot,c=at&&byKey(at.of);
  if(!c||c.off){   // this is not about a range that was written here
   const same=cells.filter(c=>!c.off);if(!same.length)break;
   const near=same.find(c=>c.line===r.error.line)||same.find(c=>c.guess)||same[0];near.off=true;
   // Does the program need the halting machine by itself? Then no choice of ranges will do without it.
   if(!deep&&!lost){lost=true;if(attempt(base,{machine}).error){for(const c of cells)c.off=true;good=first;break}}
   continue;
  }
  const s=r.spans.get(c.fn)?.get(c.key);c.tries++;
  /* The same analysis says what the other places can hold. One that is past its range would be
     refused next, whatever becomes of this one, so all of them move at once. */
  if(effort)for(const d of cells)if(d!==c&&!d.off&&d.lo!==null&&d.hi!==null){
   const t=r.spans.get(d.fn)?.get(d.key);if(!t)continue;
   if(d.guess&&(t[0]===null||t[1]===null||t[0]<d.lo||t[1]>d.hi))d.off=true;
   else if(d.under!==undefined&&(t[0]===null||t[0]<d.lo)){d.lo=d.under;delete d.under}
  }
  const move=(side,far)=>{
   if(side==='lo'&&far&&c.under!==undefined){c.lo=c.under;delete c.under;return}
   if(effort&&c.tries>9&&far){c.off=true;return}
   const up=side==='hi',now=c[side],known=s?.[up?1:0];
   if(!far||now===null)return;
   // What is refused twice grows with every trip. One size is left to try, the largest.
   const most=up?(1n<<64n)-1n:-(1n<<63n);
   // The same step as the last time: then it never ends.
   const step=known==null?null:known-now,creeps=step!==null&&step===c['step'+side];c['step'+side]=step;
   if(known!=null&&(up?known>now:known<now)&&c.tries<3&&!creeps)c[side]=known;
   else if(now===most||c.tries>3)c.off=true;else c[side]=most;
  };
  move('hi',at.over);move('lo',at.under);
 }
 // A few rounds may have run out. Then only what is proved by itself stays.
 if(!good){for(const c of cells)if(c.guess)c.off=true;good=attempt(text(),{machine});if(good.error){for(const c of cells)c.off=true;good=first}}
 /* Is the limit reached? If no run came there, try the values that were seen. The
    checker either proves them or names an input that goes further. */
 if(deep&&!good.error)for(const c of cells)for(const side of ['lo','hi']){
  if(c.off||c[side]===null)continue;
  for(let i=0;i<6;i++){
   const s=seen(c);if(!s||s[side]===c[side])break;
   if(side==='hi'?s.hi>c.hi:s.lo<c.lo)throw Error('A run went past a proved limit of '+c.name+' on line '+c.line+'.');
   const r=attempt(text(x=>x===c?side==='hi'?[c.lo,s.hi]:[s.lo,c.hi]:null),{machine:tiny?undefined:false,effort:300000});
   if(!r.error){c[side]=s[side];break}
   const m=/for example in \w+\((.*)\)\.$/.exec(r.error.message),before=s[side];
   if(!m||byKey(r.error.spot?.of)!==c)break;
   let args;try{args=R.readArgs('['+m[1]+']')}catch{break}
   watch.get(c.fn).go(args,200000);if(seen(c)[side]===before)break;
  }
 }
 const missed=cells.find(c=>c.asked&&(c.off||c.lo===null||c.hi===null));
 // Without the word, the program is refused too. That comes first.
 if(first.error&&cells.some(c=>c.off||c.lo===null||c.hi===null))return {...none,error:first.error};
 if(missed){
  const up=missed.off||missed.hi===null,s=seen(missed);
  const e={diagnostic:true,ok:false,code:'Range',line:missed.line,message:'No limit was found for '+(missed.kind==='result'?'the result of '+missed.name:missed.name)+', so it cannot be a smart int. '+(s&&s.lo!==s.hi?'It is already '+(up?s.hi:s.lo)+' for '+missed.fn+'('+(up?s.high:s.low).map(say).join(', ')+'). ':'')+'Give the inputs a range, such as n: int[0..1000], or write int, which has no limit.'};
  return {...none,error:e};
 }
 // The report: every place with what is proved and what was reached.
 const vars=[],done=good.fns||fns;
 for(const f of done){
  const w=watch.get(f.name)?.seen;
  const shown=(f,args)=>f.name+'('+R.given(f,args).map(say).join(', ')+')';
 const tell=(kind,name,line,lo,hi,s,more={})=>{
   const both=lo!==null&&hi!==null;
   vars.push({fn:f.name,kind,name,line,lo,hi,...(both?{bits:bits(lo,hi),store:store(lo,hi)}:{bits:null,store:null}),
    ...(s?{low:s.lo,high:s.hi}:{}),exact:both&&!!s&&s.lo===lo&&s.hi===hi,
    ...(s?{reach:{low:shown(f,s.low),high:shown(f,s.high)}}:{}),...more});
  };
  for(const p of f.params)if(!p.hide){const [lo,hi]=p.type==='int'?[p.floor??p.domain?.[0]??null,p.ceiling??p.domain?.[1]??null]:p.type.startsWith('text')?[0n,255n]:p.cells?.domain??[null,null];tell(p.out?'result':'input',p.out?f.name:p.name,f.line,lo,hi,null,p.type==='int'?{}:{count:Number(/\d+/.exec(p.type)?.[0]??0)||null})}
  const met=new Set();
  each(f.body,s=>{
   if(s.counter)s={k:'for',name:s.counter.of.split('@')[0],line:s.line,counter:s.counter};
   // Only what the source names. The compiler's own helpers are left out.
   if(!['let','var','array','for'].includes(s.k)||!s.name||s.counts||met.has(s.name+'@'+s.line)||!new RegExp('\\b'+s.name.replace(/[^\w.]/g,'')+'\\b').test(lines[s.line-1]||''))return;
   const key=s.name+'@'+s.line;met.add(key);
   const c=cells.find(c=>c.fn===f.name&&c.key===key),r=good.spans?.get(f.name)?.get(key),d=s.counter?null:f.layout.find(x=>x.name===s.name&&x.line===s.line),own=s.cells?.domain||s.domain;
   if(s.bool)return tell('bool',s.name,s.line,0n,1n,w?.get(key));
   let lo=c&&!c.off?c.lo:r?.[0]??null,hi=c&&!c.off?c.hi:r?.[1]??null;
   if(own){lo=lo===null||own[0]>lo?own[0]:lo;hi=hi===null||own[1]<hi?own[1]:hi}
   if(s.k!=='array'&&d){if(d.lo!=null&&(lo===null||BigInt(d.lo)>lo))lo=BigInt(d.lo);if(d.hi!=null&&(hi===null||BigInt(d.hi)<hi))hi=BigInt(d.hi)}
   tell(s.k==='array'?'array':s.k==='for'?'loop':'int',s.name,s.line,lo,hi,w?.get(key),s.k==='array'?{count:s.exact}:{});
  });
  if(f.type==='int'&&!f.unit&&!f.fields&&!f.gives?.exact){   // the number of elements, if it returns a list
   const c=cells.find(c=>c.kind==='result'&&c.name===f.name),r=good.spans?.get(f.name)?.get('return'),a=f.analysis;
   let lo=c&&!c.off?c.lo:r?.[0]??null,hi=c&&!c.off?c.hi:r?.[1]??null;
   if(f.domain){lo=lo===null||f.domain[0]>lo?f.domain[0]:lo;hi=hi===null||f.domain[1]<hi?f.domain[1]:hi}
   if(a?.lo!=null&&(lo===null||BigInt(a.lo)>lo))lo=BigInt(a.lo);if(a?.hi!=null&&(hi===null||BigInt(a.hi)<hi))hi=BigInt(a.hi);
   tell('result',f.name,f.line,lo,hi,f.maybe?null:w?.get('return'),f.gives?{length:true}:{});
  }
 }
 const out=cells.every(c=>c.off)?base:text();
 return {source:out,vars:vars.sort((a,b)=>a.line-b.line||(a.kind==='result')-(b.kind==='result')),changed:out!==base,promised};
}
const group=n=>String(n).replace(/\B(?=(\d{3})+(?!\d))/g,',');
function report(r){
 const rows=r.vars.map(v=>{
  const what=v.length?'elements that '+v.name+' returns':(v.kind==='result'?'result of ':'')+v.name+(v.count?' · '+v.count+' elements':'');
  if(v.lo===null||v.hi===null)return [String(v.line),what,v.lo!==null?group(v.lo)+' and up':v.hi!==null?group(v.hi)+' and down':'no limit found','grows as needed',''];
  const space=v.bits+(v.bits===1?' bit':' bits')+' · '+(v.store??Math.ceil(v.bits/8)+' bytes');
  return [String(v.line),what,group(v.lo)+' to '+group(v.hi),space,v.kind==='input'?'given':v.exact?'exact, '+(v.lo===v.hi?'always':v.reach.low===v.reach.high?v.reach.low:v.reach.low+' and '+v.reach.high):v.reach?'proved; runs reached '+group(v.low)+' to '+group(v.high):'proved'];
 });
 const head=['line','number','range','space',''],w=[0,1,2,3].map(i=>Math.max(...[head,...rows].map(x=>x[i].length)));
 return [head,...rows].map(x=>x.map((s,i)=>i<4?s.padEnd(w[i]):s).join('   ').trimEnd()).join('\n');
}
return {find,report,store,bits,asks,plain};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Smart;
