/* What mathematics knows about some loops, for cost.js and least.js. The rules here are
   about numbers, not about programs: how fast Newton's method closes in on a root, how
   many primes there are, how long the chains of remainders are. Theory.lean and Primes.lean prove them. */
const Theory=(()=>{
'use strict';
const same=(a,b)=>JSON.stringify(a,plain)===JSON.stringify(b,plain),plain=(k,v)=>k==='line'||k==='site'?undefined:typeof v==='bigint'?String(v):v;
const kids=s=>[s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)].filter(Array.isArray);
function writes(body,out=new Set()){for(const s of body){if(['set','put'].includes(s.k))out.add(s.name);for(const i of s.e?.changes||[])out.add(s.e.args[i].name);kids(s).forEach(b=>writes(b,out))}return out}
const inverse={'<':'>=','<=':'>','>':'<=','>=':'<','==':'!=','!=':'=='},num=(v,line)=>({k:'num',v:BigInt(v),line});

/* ---- Signs that play no part ----
   |x % y| = |x| % |y|, |x / y| = |x| / |y| and |x * y| = |x| * |y|. A function whose loops ask
   only whether such numbers are zero does the same for a as for |a|. So its limits need to be
   proved for inputs from 0 up only. Three kinds of numbers: 'as' is never negative and stays
   as it is, 'size' is replaced by its magnitude, and 'most' by something that is not smaller.
   A test about the last two may go either way, so both ways are followed. */
/* Does every large input take the same way? A run is followed with the input as a letter n,
   where each number is a * n + b. A test about a * n + b that says one thing at n = K and
   moves away from 0 says it for all n >= K. If a run gets to its end like that, every input
   from K up makes the same steps as K itself, and so on for -K. */
function alike(fn,K,most=3000){
 if(fn.fields||fn.params.length!==1||fn.params[0].type!=='int')return false;
 const Lost={},Done={},cap=1n<<32n;let left=most;
 const run=side=>{
  const env=new Map([[fn.params[0].name,[side,0n]]]);   // the input is side * n, for n >= K
  const kept=(a,b)=>{if(a>=cap||a<=-cap||b>=cap||b<=-cap)throw Lost;return [a,b]};
  const sign=([a,b])=>{if(!a)return b<0n?-1:b>0n?1:0;const v=a*K+b;if(a>0n&&v>0n)return 1;if(a<0n&&v<0n)return -1;throw Lost};
  const expr=e=>{
   if(--left<0)throw Lost;
   if(e.k==='num')return kept(0n,BigInt(e.v));if(e.k==='name'){const v=env.get(e.name);if(!v)throw Lost;return v}
   if(e.k!=='binary'||inverse[e.op])throw Lost;const [a,b]=expr(e.a),[c,d]=expr(e.b);
   if(e.op==='+')return kept(a+c,b+d);if(e.op==='-')return kept(a-c,b-d);
   if(e.op==='*'){if(a&&c)throw Lost;return kept(a*d+c*b,b*d)}
   if((e.op==='/'||e.op==='%')&&!a&&!c&&d)return kept(0n,e.op==='/'?b/d:b%d);throw Lost;
  };
  const test=e=>{
   if(e.k==='logic')return e.op==='and'?test(e.a)&&test(e.b):test(e.a)||test(e.b);
   if(e.k!=='binary'||!inverse[e.op])throw Lost;const [a,b]=expr(e.a),[c,d]=expr(e.b),s=sign([a-c,b-d]);
   return {'<':s<0,'<=':s<=0,'>':s>0,'>=':s>=0,'==':s===0,'!=':s!==0}[e.op];
  };
  const block=b=>{for(const s of b)switch(s.k){
   case 'let':case 'var':case 'set':if(s.domain||s.floor!=null||s.ceiling!=null)throw Lost;env.set(s.name,expr(s.e));break;
   case 'while':while(test(s.e))block(s.body);break;
   case 'if':block(test(s.e)?s.yes:s.no);break;
   case 'return':expr(s.e);throw Done;
   default:throw Lost;
  }};
  try{block(fn.body)}catch(e){if(e===Done)return true;if(e!==Lost)throw e}return false;
 };
 const p=fn.params[0];return run(1n)&&((p.floor??p.domain?.[0]??-1n)>=0n||run(-1n));
}
/* x * x < 1000 says the same as x <= 31 and x >= -31, which is about x itself. */
function flat(e){
 if(e?.k!=='binary'||!['<','<=','>','>='].includes(e.op))return null;
 const square=x=>x.k==='binary'&&x.op==='*'&&x.a.k==='name'&&x.b.k==='name'&&x.a.name===x.b.name,turn={'<':'>','<=':'>=','>':'<','>=':'<='};
 let x=e.a,c=e.b,op=e.op;if(!square(x)){[x,c]=[c,x];op=turn[op]}if(!square(x)||c.k!=='num')return null;
 const most=BigInt(c.v)-(op==='<'||op==='>='?1n:0n);if(most<0n)return null;   // x * x <= most, or not
 let r=BigInt(Math.floor(Math.sqrt(Number(most))));while(r*r>most)r--;while((r+1n)*(r+1n)<=most)r++;
 const is=(op,v)=>({k:'binary',op,line:e.line,a:x.a,b:{k:'num',v,line:e.line}});
 return op[0]==='<'?{k:'logic',op:'and',line:e.line,a:is('<=',r),b:is('>=',-r)}:{k:'logic',op:'or',line:e.line,a:is('>',r),b:is('<',-r)};
}
/* A run in a mirror: if every number of a run changes its sign, each step still holds, as long as
   tests ask only whether two such numbers are equal, and products have one such number each.
   -7 / 2 = -(7 / 2) here. So the function takes as long for -n as for n. */
const mirrors=new WeakMap();
function mirrored(fn){
 if(mirrors.has(fn))return mirrors.get(fn);mirrors.set(fn,null);
 const free=fn.params.filter(p=>p.type==='int'&&!((p.floor??p.domain?.[0]??-1n)>=0n));
 if(!free.length||fn.fields||fn.even||fn.params.some(p=>p.type!=='int'))return null;
 const Never={},turns=new Map(free.map(p=>[p.name,true]));for(const p of fn.params)if(!turns.has(p.name))turns.set(p.name,false);let changed=true;
 // true: changes its sign. false: stays. null: it is 0, which does both.
 const one=(a,b)=>{if(a===null)return b;if(b===null||a===b)return a;throw Never};
 const expr=e=>{
  if(e.k==='num')return e.v===0n?null:false;
  if(e.k==='name'){if(!turns.has(e.name))throw Never;return turns.get(e.name)}
  if(e.k!=='binary'||inverse[e.op])throw Never;const a=expr(e.a),b=expr(e.b);
  if('+-'.includes(e.op))return one(a,b);if(a===null)return null;if(e.op==='*')return b===null?null:a!==b;if(e.op==='/')return b===null?a:a!==b;if(e.op==='%')return a;throw Never;
 };
 const test=e=>{if(e.k==='logic'){test(e.a);test(e.b);return}if(e.k!=='binary'||!inverse[e.op])throw Never;const w=one(expr(e.a),expr(e.b));if(w&&!'!='.includes(e.op[0]))throw Never};
 const block=b=>{for(const s of b)switch(s.k){
  case 'let':case 'var':case 'set':{if(s.domain||s.floor!=null||s.ceiling!=null)throw Never;const w=expr(s.e),o=turns.has(s.name)?turns.get(s.name):null,n=one(o,w);if(!turns.has(s.name)||n!==o){turns.set(s.name,n);changed=true}break}
  case 'while':if(s.keeps?.length||s.decreases)throw Never;test(s.e);block(s.body);break;
  case 'if':test(s.e);block(s.yes);block(s.no);break;
  case 'return':expr(s.e);break;
  default:throw Never;
 }};
 try{while(changed){changed=false;block(fn.body)}}catch(e){if(e!==Never)throw e;return null}
 const out={...fn,params:fn.params.map(p=>free.includes(p)?{...p,floor:0n,ceiling:undefined,domain:undefined}:p),requires:[],assertions:[],floor:undefined,domain:undefined,even:true};
 mirrors.set(fn,out);return out;
}
const evens=new WeakMap(),order=['as','size','most'],worse=(a,b)=>order[Math.max(order.indexOf(a),order.indexOf(b))];
function even(fn,find){
 if(evens.has(fn))return evens.get(fn);evens.set(fn,null);
 const free=fn.params.filter(p=>p.type==='int'&&!((p.floor??p.domain?.[0]??-1n)>=0n));
 if(!free.length||fn.fields||fn.params.some(p=>p.type!=='int'))return null;
 const Never={},class_=new Map();let changed=true;
 const put=(n,c)=>{const o=class_.get(n),w=o?worse(o,c):c;if(w!==o){class_.set(n,w);changed=true}};
 for(const p of fn.params)put(p.name,free.includes(p)?'size':'as');
 function expr(e){   // [kind, what stands for it]
  switch(e.k){
   case 'num':return [e.v<0n?'size':'as',{...e,v:e.v<0n?-e.v:e.v}];
   case 'name':return [class_.get(e.name)||'as',e];
   case 'binary':{
    if(inverse[e.op])throw Never;
    const [c,a]=expr(e.a),[d,b]=expr(e.b),w=worse(c,d);
    if(e.op==='+')return [w==='as'?'as':'most',{...e,a,b}];
    if(e.op==='-')return [e.a.k==='num'&&e.a.v===0n?d==='as'?'size':d:'most',{...e,op:'+',a,b}];
    if(e.op==='*')return [w,{...e,a,b}];
    if(e.op==='/'&&d!=='most')return [w,{...e,a,b}];
    if(e.op==='%'&&w!=='most')return [w,{...e,a,b}];
    throw Never;
   }
   case 'call':{
    const xs=e.args.map(expr);if(xs.some(x=>x[0]==='most'))throw Never;
    if(e.name!==fn.name&&!(find(e.name)&&even(find(e.name),find)))throw Never;
    return ['most',{...e,args:xs.map(x=>x[1])}];
   }
  }
  throw Never;
 }
 function test(e){
  if(e.k==='logic')return {...e,a:test(e.a),b:test(e.b)};
  if(e.k!=='binary'||!inverse[e.op])throw Never;
  const [c,a]=expr(e.a),[d,b]=expr(e.b),nil=x=>x.k==='num'&&x.v===0n;
  if(c==='as'&&d==='as'||'!='.includes(e.op[0])&&(c!=='most'&&nil(e.b)||d!=='most'&&nil(e.a)))return {...e,a,b};
  return {...e,op:'<',a,b:{k:'any',small:true,line:e.line}};
 }
 const block=b=>b.map(s=>{
  switch(s.k){
   case 'let':case 'var':case 'set':{if(s.domain||s.floor!=null||s.ceiling!=null)throw Never;const [c,e]=expr(s.e);put(s.name,c);return {...s,e}}
   case 'while':return {...s,e:test(s.e),body:block(s.body),keeps:[],decreases:undefined};
   case 'forever':return {...s,body:block(s.body)};
   case 'for':if(s.from||s.parallel||s.start<0n)throw Never;put(s.name,'as');return {...s,body:block(s.body)};
   case 'if':return {...s,e:test(s.e),yes:block(s.yes),no:block(s.no)};
   case 'return':case 'recur':return {...s,e:expr(s.e)[1]};
   case 'print':if(!s.e)return s;return {...s,e:expr(s.e)[1]};
  }
  throw Never;
 });
 try{
  let body;while(changed){changed=false;body=block(fn.body)}
  // A recursive function was asked about above, before the answer was known.
  const out={...fn,params:fn.params.map(p=>free.includes(p)?{...p,floor:0n,ceiling:undefined,domain:undefined}:p),body,requires:(fn.requires||[]).filter(r=>{try{return same(test(r.e),r.e)}catch(e){if(e!==Never)throw e;return false}}),assertions:[],floor:undefined,domain:undefined,even:true};
  evens.set(fn,out);return out;
 }catch(e){if(e!==Never)throw e;return null}
}

/* ---- One trip as formulas ----
   The numbers after a trip without branches, in the numbers before it, and the tests that
   hold when it goes on. A branch that always returns is a test. */
const leaves=b=>{const s=b.at(-1);return !!s&&(s.k==='return'||s.k==='if'&&leaves(s.yes)&&leaves(s.no))};
function circuit(s){
 const env=new Map(),tests=[];let early=false;
 const put=e=>e.k==='num'?e:e.k==='name'?env.get(e.name)||e:e.k==='binary'||e.k==='logic'?{...e,a:put(e.a),b:put(e.b)}:{k:'any'};
 const know=(e,yes)=>{if(e.k==='logic'){if((e.op==='and')===yes){know(e.a,yes);know(e.b,yes)}return}if(e.k==='binary'&&inverse[e.op])tests.push({...put(e),op:yes?e.op:inverse[e.op]})};
 if(s.k==='while')know(s.e,true);else if(s.k!=='forever')return null;
 const walk=b=>{for(const x of b){
  if(['let','var','set'].includes(x.k))env.set(x.name,put(x.e));
  else if(x.k==='if'&&leaves(x.yes)){early=true;know(x.e,false);if(!walk(x.no))return false}
  else if(x.k==='if'&&leaves(x.no)&&x.no.length){early=true;know(x.e,true);if(!walk(x.yes))return false}
  else return false;
 }return true};
 return walk(s.body)?{env,tests,early}:null;
}
/* The same formula has the same text: sums are collected, products are sorted, and
   a / b / c is a / (b * c), which is right for numbers that are not negative. */
function text(e){
 const p=sum(e);return [...p].sort((a,b)=>a[0]<b[0]?-1:1).map(([m,c])=>c+'*'+m).join('+')||'0';
}
function sum(e){
 const out=new Map(),put=(m,c)=>{const v=(out.get(m)||0n)+c;if(v)out.set(m,v);else out.delete(m)};
 if(e.k==='num')put('',e.v);
 else if(e.k==='name')put(e.name,1n);
 else if(e.k==='binary'&&(e.op==='+'||e.op==='-')){for(const [m,c] of sum(e.a))put(m,c);for(const [m,c] of sum(e.b))put(m,e.op==='+'?c:-c)}
 else if(e.k==='binary'&&e.op==='*'){for(const [m,c] of sum(e.a))for(const [n,d] of sum(e.b))put([...m.split('*'),...n.split('*')].filter(Boolean).sort().join('*'),c*d)}
 else if(e.k==='binary'&&e.op==='/'){let a=e.a,b=[e.b];while(a.k==='binary'&&a.op==='/'){b.push(a.b);a=a.a}put('['+text(a)+' over '+text(b.reduce((x,y)=>({k:'binary',op:'*',a:x,b:y})))+']',1n)}
 else put('?'+(sum.serial=(sum.serial||0)+1),1n);
 return out;
}
/* A number that is set last, from numbers that then stay, is known in every trip but the
   first: after y = n / x, the y of the next trip is n / x. */
function settled(s,c){
 const last=new Map(),end=[];for(const x of s.body)if(['let','var','set'].includes(x.k)){for(const [n,e] of last)if(names(e).has(x.name))last.delete(n);last.set(x.name,x.e)}else if(x.k!=='if')return null;
 const w=writes(s.body);for(const [n,e] of last)if(w.has(n)&&!names(e).has(n)&&[...names(e)].every(m=>!c.env.has(m)||w.has(m)))end.push([n,e]);
 // One at a time: x = y and y = ... x ... are not both known from the other.
 return end.map(([n,e])=>{const at=new Map([[n,e]]);return {of:n,env:new Map([...c.env].map(([m,x])=>[m,put(x,at)])),tests:c.tests.map(x=>put(x,at)),early:c.early}});
}
const names=(e,out=new Set())=>{if(e.k==='name')out.add(e.name);for(const x of [e.a,e.b,...e.args||[]])if(x)names(x,out);return out};
const put=(e,at)=>e.k==='num'?e:e.k==='name'?at.get(e.name)||e:e.k==='binary'||e.k==='logic'?{...e,a:put(e.a,at),b:put(e.b,at)}:{k:'any'};
/* x -> (a*x + n / x^(p-1)) / (a+1), as long as x^p > n. Let r be the whole root of n. Then
   x >= r+1, so n / x^(p-1) <= r, and x - r falls to a/(a+1) of what it was, or less.
   Each answer: k = a+1, and late if this is so from the second trip on. */
const rooted=new WeakMap();
function roots(s){
 if(rooted.has(s))return rooted.get(s);
 const c=circuit(s),out=[],w=writes(s.body);rooted.set(s,out);if(!c)return out;
 const step=(x,e)=>{   // is e such a step from x?
  if(e.k!=='binary'||e.op!=='/'||e.b.k!=='num'||e.b.v<2n)return null;
  const a=e.b.v-1n,rest=sum(e.a);if(rest.get(x)!==a||rest.size!==2)return null;
  const [m,one]=[...rest].find(([m])=>m!==x),q=/^\[1\*(\w+) over 1\*([\w*]+)\]$/.exec(m);if(!q||one!==1n||w.has(q[1])||!q[2].split('*').every(v=>v===x))return null;
  return {n:q[1],p:q[2].split('*').length+1,k:e.b.v,m};
 };
 const over=(tests,x,r,e)=>tests.some(t=>{   // does a test say x^p > n?
  const [a,b]=t.op==='>'?[t.a,t.b]:t.op==='<'?[t.b,t.a]:[];if(!a)return false;
  const l=text(a),y=text(b);return l==='1*'+Array(r.p).fill(x).join('*')&&y==='1*'+r.n||l==='1*'+x&&(y==='1*'+r.m||y===text(e));
 });
 for(const v of [c,...settled(s,c)||[]])for(const [x,e] of v.env)if(w.has(x)&&x!==v.of){
  const r=step(x,e);if(r&&over(v.tests,x,r,e))out.push({x,n:r.n,p:r.p,k:r.k,late:!!v.of,ahead:c.env.get(x).k==='name'?c.env.get(x).name:null,early:c.early,more:(c.early?1n:0n)+(v.of?1n:0n)});
 }
 return out;
}
/* ---- Primes ----
   A loop that tries i = 2, 3, 4, ... and stops at the first one that divides k. One k alone
   can take sqrt(k) trips. But over all k up to M few take so many. At most 6*M / log M of
   them are prime (primes_high, Chebyshev), and of the others at most M / p have p as their least divisor,
   with p up to sqrt(M). So these take at most 6*M / log(sqrt M) * sqrt(M) together.
   With i = 3, 5, 7, ... or i = 5, 7, 11, 13, ... the factors 2 and 3 of k count for nothing,
   and more k have only one divisor that the loop can find: k = 2^j * p. As long as 2^j is
   at most sqrt(M), there are 12 * M / 2^j / log M of them, so 24 * M / log M for all j. The
   others are 2 * sqrt(M) at most, which is below 3 * M / log M. With 3^i as well the sum of
   all 1 / (2^j * 3^i) is 3 and not 2, and the others are below 9 * M / log M. */
const starts=[{a:2n,d:1n,at:['0'],share:6n,twos:0},{a:3n,d:2n,at:['0'],share:28n,twos:1},{a:5n,d:6n,at:['0','2'],share:46n,twos:2}];
const sifted=new WeakMap();
// Every trip that is followed by another one has seen that k is not a multiple of i.
function sift(s){
 if(sifted.has(s))return sifted.get(s);sifted.set(s,null);
 if(s.k!=='while'&&s.k!=='forever'||s.parallel)return null;
 const w=writes(s.body),Never={},ends=[];let left=64;
 // A test on this way: true, false, or null if either can be.
 const known=(e,env)=>{
  if(e.k==='logic'){const a=known(e.a,env),b=known(e.b,env),stop=e.op==='or';return a===stop||b===stop?stop:a===null||b===null?null:!stop}
  if(e.k==='binary'&&inverse[e.op]){const a=put(e.a,env),b=put(e.b,env);if(a.k==='num'&&b.k==='num')return {'<':a.v<b.v,'<=':a.v<=b.v,'>':a.v>b.v,'>=':a.v>=b.v,'==':a.v===b.v,'!=':a.v!==b.v}[e.op]}
  return null;
 };
 const learn=(e,yes,env,list)=>{if(e.k==='logic'){if((e.op==='and')===yes){learn(e.a,yes,env,list);learn(e.b,yes,env,list)}return}if(e.k==='binary'&&inverse[e.op])list.push({...put(e,env),op:yes?e.op:inverse[e.op]})};
 const ways=(e,env,list)=>{   // the ways through a test: [is it true, what is known then]
  if(e.k==='logic'){const out=[];for(const [y,l] of ways(e.a,env,list))if(y===(e.op==='or'))out.push([y,l]);else out.push(...ways(e.b,env,l));return out}
  const k=known(e,env);return [true,false].filter(y=>k===null||k===y).map(y=>{const l=[...list];learn(e,y,env,l);return [y,l]});
 };
 const walk=(b,i,env,list,rest)=>{
  if(left--<0)throw Never;
  for(;i<b.length;i++){
   const x=b[i];
   if(x.e?.changes)throw Never;
   if(['let','var','set'].includes(x.k)){env.set(x.name,put(x.e,env));continue}
   if(x.k==='return'||x.k==='recur')return;
   if(x.k==='print'||x.k==='put')continue;
   if(x.k==='if'){for(const [y,l] of ways(x.e,env,list))walk(y?x.yes:x.no,0,new Map(env),l,[[b,i+1],...rest]);return}
   throw Never;
  }
  if(rest.length){const [[c,j],...r]=rest;return walk(c,j,env,list,r)}
  if(s.k==='while'&&known(s.e,env)===false)return;
  const l=[...list];if(s.k==='while')learn(s.e,true,env,l);ends.push({env,here:list,next:l});
 };
 try{for(const [y,l] of s.k==='while'?ways(s.e,new Map(),[]):[[true,[]]])if(y)walk(s.body,0,new Map(),l,[])}catch(e){if(e!==Never)throw e;return null}
 if(!ends.length)return null;
 const seen=new Map();   // k and i, with each c for which this way knows that i + c does not divide k
 const asks=(q)=>{const out=new Map();for(const t of q.here)if(t.op==='!='&&t.b.k==='num'&&t.b.v===0n&&t.a.k==='binary'&&t.a.op==='%'&&t.a.a.k==='name'&&!w.has(t.a.a.name)){
  const x=sum(t.a.b),v=[...x.keys()].filter(Boolean);if(v.length!==1||x.get(v[0])!==1n||!w.has(v[0]))continue;const id=t.a.a.name+' '+v[0];out.set(id,(out.get(id)||new Set()).add(String(x.get('')||0n)))}return out};
 const all=ends.map(asks);
 for(const [id] of all[0]){
  const [k,i]=id.split(' '),d=ends.map(q=>{const x=q.env.get(i)&&sum(q.env.get(i));return x&&x.get(i)===1n&&x.size===2&&x.has('')?x.get(''):null})[0];
  const same_=ends.every(q=>{const x=q.env.get(i)&&sum(q.env.get(i));return x&&x.get(i)===1n&&x.size===2&&x.get('')===d});
  const f=starts.filter(f=>f.d===d&&f.at.every(c=>all.every(m=>m.get(id)?.has(c))));
  if(same_&&f.length){const r={k,i,starts:f};sifted.set(s,r);return r}
 }
 return null;
}
// Does a loop or a function that it calls look for divisors of n in a loop of its own?
function sieves(s,n,find,depth=0){
 let y=false;const inner=(b,n,deep)=>{for(const x of b){const loop=['while','for','forever'].includes(x.k);
  (function look(e){if(!e||typeof e!=='object'||y)return;if(e.k==='binary'&&e.op==='%'&&(deep||loop)&&e.a.k==='name'&&e.a.name===n)y=true;
   if(e.k==='call'&&depth<4){const g=find(e.name);if(g)e.args.forEach((a,i)=>{if(a.k==='name'&&a.name===n&&g.params[i]?.type==='int'&&sieves(g,g.params[i].name,find,depth+1))y=true})}
   for(const v of [e.a,e.b,e.index,...e.args||[]])if(v)look(v)})(x.e);
  for(const c of kids(x))inner(c,n,deep||loop)}};
 inner(s.body,n,false);return y;
}
/* ---- Chains of remainders ----
   x, y = y, x % y until y is 0. For one i the chain of (M, i) may be short, but not for all:
   each fraction p/q with |i/M - p/q| < 1/(2*q*q) is a step of its own (Legendre). For each q
   up to sqrt(M/2) and each p without a common factor there are M / (2*q*q) such i or more.
   Together that is at least M/8 * ln(M/2) steps for i = 1, ..., M. */
const chained=new WeakMap();
function chain(s){
 if(chained.has(s))return chained.get(s);chained.set(s,null);
 const c=s.k==='while'&&circuit(s);if(!c||c.early||c.tests.length!==1)return null;const [t]=c.tests,w=writes(s.body);
 if(t.a?.k!=='name'||t.b?.k!=='num'||!(['!=','>'].includes(t.op)&&t.b.v===0n||t.op==='>='&&t.b.v===1n))return null;
 const y=t.a.name,e=c.env.get(y);if(e?.k!=='binary'||e.op!=='%'||e.a.k!=='name'||e.b.k!=='name'||e.b.name!==y)return null;
 const x=e.a.name,z=c.env.get(x);if(x===y||z?.k!=='name'||z.name!==y||!w.has(x))return null;
 const r={x,y};chained.set(s,r);return r;
}
// The same as calls: if y == 0: return x, and then return f(y, x % y).
const linked_=new WeakMap();
function linked(fn){
 if(linked_.has(fn))return linked_.get(fn);linked_.set(fn,null);
 if(fn.params.length!==2||fn.params.some(p=>p.type!=='int'))return null;
 const b=fn.body,s=b[0],r=s?.k==='if'&&(s.yes.length===1&&s.yes[0].k==='return'&&s.yes[0].e.k!=='call'?s.no.length?s.no:b.slice(1):null),t=s?.e;if(!r||r.length!==1||!['return','recur'].includes(r[0].k))return null;
 const args=r[0].e.args,[u,v]=fn.params.map(p=>p.name);if(r[0].k==='return'&&(r[0].e.k!=='call'||r[0].e.name!==fn.name)||args?.length!==2)return null;
 for(const [x,y,i] of [[u,v,0],[v,u,1]]){
  const m=args[1-i],n=args[i],zero=t.k==='binary'&&t.a.k==='name'&&t.a.name===y&&t.b.k==='num'&&(['==','<='].includes(t.op)&&t.b.v===0n||t.op==='<'&&t.b.v===1n);
  if(zero&&n.k==='name'&&n.name===y&&m.k==='binary'&&m.op==='%'&&m.a.k==='name'&&m.a.name===x&&m.b.k==='name'&&m.b.name===y){const o={x:i,y:1-i};linked_.set(fn,o);return o}
 }
 return null;
}
/* ---- Loops that divide and multiply ----
   x is halved, or becomes 3*x + 1: each trip depends on remainders of x alone. All numbers
   x = M*q + r with the same r take the same way for a while, and stay formulas a*q + b. If
   a*q + b is below M*q + r at some point, every such x falls below where it began. If that
   is so for all r, or the loop ends, then it ends for every x: the least x that does not
   end would have to lead to a smaller one. Where a remainder cannot be told, M grows. */
const Vague=Symbol(),Split=Symbol();   // a test about something else, and one that needs a larger M
function affine(s,x,{B,most,far=120}){
 const count=s.k==='recur'?null:s.e||null;let q0=0n;
 const ge=([a,b])=>{   // is a*q + b >= 0 for all q from q0 on, or for none?
  if(a===0n)return b>=0n;const at=a>0n?(-b+a-1n)/a:b>=0n?b/-a+1n:0n;if(at>q0)q0=at;return a>0n};
 const value=(e,env)=>{
  if(e.k==='num')return [0n,e.v];if(e.k==='name')return env.get(e.name)??null;
  if(e.k!=='binary'||inverse[e.op])return null;const u=value(e.a,env),v=value(e.b,env);if(u===Split||v===Split)return Split;if(!u||!v)return null;
  if(e.op==='+')return [u[0]+v[0],u[1]+v[1]];if(e.op==='-')return [u[0]-v[0],u[1]-v[1]];
  if(e.op==='*')return v[0]===0n?[u[0]*v[1],u[1]*v[1]]:u[0]===0n?[v[0]*u[1],v[1]*u[1]]:null;
  if(e.op!=='/'&&e.op!=='%'||v[0]!==0n||v[1]<=0n)return null;
  const d=v[1];if(!ge(u)){const w=value_(e.op,[-u[0],-u[1]],d);return w===Split||!w?w:[-w[0],-w[1]]}
  return value_(e.op,u,d);
 };
 // The quotient or the remainder of a*q + b >= 0. For numbers below 0, both only change their sign.
 const value_=(op,u,d)=>{
  if(!ge(u))return null;if(u[0]%d!==0n)return Split;
  // a*q + b >= 0 and d divides a, so this is as for whole numbers from 0 up, also where b < 0.
  const m=((u[1]%d)+d)%d;return op==='%'?[0n,m]:[u[0]/d,(u[1]-m)/d];
 };
 const test=(e,env)=>{
  if(e.k==='logic'){const a=test(e.a,env);return a===(e.op==='or')?a:test(e.b,env)}
  if(e.k!=='binary'||!inverse[e.op])throw Vague;const u=value(e.a,env),v=value(e.b,env);if(u===Split||v===Split)throw Split;if(!u||!v)throw Vague;
  const d=[u[0]-v[0],u[1]-v[1]];
  switch(e.op){case '<':return !ge(d);case '>=':return ge(d);case '>':return !ge([-d[0],-d[1]]);case '<=':return ge([-d[0],-d[1]])}
  if(d[0]===0n)return (d[1]===0n)===(e.op==='==');ge(d);if(d[1]%d[0]===0n&&-d[1]/d[0]>=q0)q0=-d[1]/d[0]+1n;return e.op==='!=';
 };
 // Follow statements: true if the loop is left here.
 const run=(b,env)=>{for(const y of b){
  if(y.e?.changes)throw Vague;
  if(['let','var','set'].includes(y.k)){if(y.domain||y.floor!=null)throw Vague;const v=value(y.e,env);if(v===Split){if(needs.has(y.name))throw Split;env.set(y.name,null)}else env.set(y.name,v)}
  else if(y.k==='if'){const r=run(test(y.e,env)?y.yes:y.no,env);if(r)return r}
  else if(y.k==='return')return 'end';
  else if(y.k==='recur'){const v=value(y.e.args[s.at],env);if(v===Split)throw Split;env.set(x,v);return 'again'}
  else if(y.k!=='print'&&y.k!=='put')throw Vague;
 }return null};
 const needs=new Set([x]);for(let n=-1;n!==needs.size;){n=needs.size;(function look(b){for(const y of b){if(y.k==='if')names(y.e,needs);if(['let','var','set'].includes(y.k)&&needs.has(y.name))names(y.e,needs);kids(y).forEach(look)}})(s.body)}
 // One trip: null at the end of the loop.
 const trip=env=>{if(count&&!test(count,env))return null;return run(s.body,env)==='end'?null:env};
 return {
  /* All x = M*q + r, or all x = -(M*q + r) with side -1: 'ends', 'falls', 'splits', 'open' or
     'stays': it comes back to the same remainder with a number that is not smaller, so it
     does so again and again. lost are the classes that are known to stay. With wild, x can
     change its sign on the way, and what falls is its distance from 0. Where x falls by a
     fixed step only, it is followed further, to see whether it falls faster later. */
  follow(M,r,trips=far,side=1n,wild=false,lost=[]){
   q0=0n;const env=new Map([[x,[side*M,side*r]]]);let j=0,last=[M,r],first=null;this.rise=1n;this.high=0n;
   const mod=v=>((v%M)+M)%M;
   try{for(;j<trips;){
    if(!trip(env))return first&&first.steady?first:{kind:'ends',j,q0};j++;
    let v=env.get(x),way=1n;if(!v)throw Vague;if(!ge(v)){if(!wild)return first||{kind:'open',j,last};v=[-v[0],-v[1]];way=-1n;if(!ge(v))return first||{kind:'open',j,last}}last=v;if(v[0]>this.rise*M)this.rise=(v[0]+M-1n)/M;if(v[1]>this.high)this.high=v[1];
    const same=way===side&&v[0]%M===0n&&mod(v[1])===r;
    if(v[0]<M||v[0]===M&&v[1]<r){
     const keep=q0,d=[M-v[0],r-v[1]-1n];ge(d);const f={kind:'falls',j,q0,a:v[0],b:v[1],way};
     if(v[0]<M)return f;q0=keep;
     // The same remainder again: it goes on like that, by M*by in j trips, down to M*q0 + r.
     if(same)return {...f,steady:{M,r,j,by:(r-v[1])/M,q0:keep,side}};
     first??=f;if(j-first.j>24)return first;continue;
    }
    if(!first){
     // q' >= q
     const up=(a,b)=>{const keep=q0;if(a[0]>0n||a[0]===0n&&a[1]>=0n){if(ge(a))return true}q0=keep;return false};
     if(same&&up([v[0]-M,v[1]-r]))return {kind:'stays',j,q0};
     for(const c of lost)if(c.side===way&&v[0]%c.M===0n&&((v[1]-c.r)%c.M+c.M)%c.M===0n&&up([v[0],v[1]-c.r-c.M*c.q0]))return {kind:'stays',j,q0,into:c};
    }
   }}catch(e){if(e===Split)return {kind:'splits',j,last,first};if(e===Vague)return null;throw e}
   return first||{kind:'open',j,last};
  },
  // The next x after x = v, or null at the end.
  // It is undefined where another number decides, which nothing is known about.
  next(v){q0=0n;const env=new Map([[x,[0n,v]]]);let r;try{r=trip(env)}catch(e){if(e===Vague||e===Split)return undefined;throw e}return r?r.get(x)?.[1]:null},
  // Is a trip impossible for every x below 0?
  floor(){if(!count)return false;q0=0n;try{return !test(count,new Map([[x,[-1n,-1n]]]))&&q0===0n}catch(e){if(e===Split||e===Vague)return false;throw e}},
 };
}
// The variables that could decide alone, and the least common multiple of all divisors.
function driven(s){
 const w=s.at===undefined?writes(s.body):new Set([s.x]);let B=1n,ok=true;
 (function look(b){for(const y of b){(function go(e){if(!e||typeof e!=='object')return;if(e.k==='binary'&&(e.op==='/'||e.op==='%')){if(e.b.k==='num'&&e.b.v>0n)B=B/gcd(B,e.b.v)*e.b.v;else ok=false}for(const v of [e.a,e.b,...e.args||[]])go(v)})(y.e);kids(y).forEach(look)}})(s.k==='while'?[s,...s.body]:s.body);
 return !ok||B<2n||B>720n?null:{B,names:[...w]};
}
/* All classes, with M up to B^k: how many of them end or fall, which stay for ever, and
   which are left. */
function classes(s,x,B,{nodes=2000,limit=1n<<20n,wild=false,fine=1n<<10n}={}){
 const A=affine(s,x,{B}),out={left:[],stay:[],q:0n,J:0,rate:0,shift:0n,flat:false,steady:null,crosses:false,rise:1n,high:0n,M:1n,share:0,A,drift:0,trips:0};let layer=wild?[[0n,1n],[0n,-1n]]:[[0n,1n]],M=1n;
 const top=(M,r,q)=>{const n=M*q+r;if(n>out.q)out.q=n};
 for(;layer.length;){
  const next=[],later=[];
  for(const [turn,list] of [[0,layer],[1,later]])for(const [r,side] of list){
   if(nodes--<0){out.left=null;return out}
   let f=A.follow(M,r,120,side,wild,out.stay);if(!f)return null;
   if(A.rise>out.rise)out.rise=A.rise;if(A.high>out.high)out.high=A.high;
   if(f.kind==='open'&&!turn){later.push([r,side]);continue}
   // It falls, and could fall faster than by a step: only as long as there are few classes.
   if(f.kind==='splits'){if(M*B<=(f.first?fine:limit)){for(let i=0n;i<B;i++)next.push([r+i*M,side]);continue}if(f.first)f=f.first}
   const w=1/Number(M)/(wild?2:1);out.trips+=w*f.j;
   if(f.kind==='ends'){out.J=Math.max(out.J,f.j);top(M,r,f.q0);out.share+=w;continue}
   if(f.kind==='stays'){out.stay.push({M,r,q0:f.q0,side,into:f.into});top(M,r,f.q0);out.share+=w;continue}
   if(f.kind==='falls'){if(side>0n&&f.way<0n)out.crosses=true;out.J=Math.max(out.J,f.j);top(M,r,f.q0);if(f.a===M)out.flat=true;else out.rate=Math.max(out.rate,Number(f.a)/Number(M));if(f.steady&&(!out.steady||f.steady.by*f.steady.M*BigInt(out.steady.j)<out.steady.by*out.steady.M*BigInt(f.steady.j)))out.steady=f.steady;if(f.a>0n)out.drift+=w*Math.log2(Number(f.a)/Number(M));if(f.b>out.shift)out.shift=f.b;out.share+=w;continue}
   out.drift+=w*Math.log2(Number(f.last[0])/Number(M));
   out.left.push(r);out.M=M;
  }
  if(!next.length)break;layer=next;M*=B;out.M=M;
 }
 return out;
}
/* Does it end for every x, or for every x from 0 up, and after how many trips? At most
   K * digits(x) + C, or K * x + C where some numbers fall by a fixed step only. If stay is
   not empty, this is so for every x that does not come to one of the classes in it, and
   those that do never end. */
const settled_=new WeakMap(),alike_=new Map();
function settle(s){
 if(settled_.has(s))return settled_.get(s);
 // The same loop is met again each time the program is read. What it does depends on its text only.
 let key='';try{key=JSON.stringify(s,(k,v)=>{if(typeof v==='function'||v instanceof Map||v instanceof Set)throw Vague;return typeof v==='bigint'?v+'n':k==='line'?undefined:v})}catch(e){if(e!==Vague&&!(e instanceof TypeError))throw e}
 if(key&&alike_.has(key)){const r=alike_.get(key);settled_.set(s,r);return r}
 const r=settle_(s);if(key){if(alike_.size>=64)alike_.delete(alike_.keys().next().value);alike_.set(key,r)}return r;
}
function settle_(s){
 settled_.set(s,null);
 if(s.k!=='while'&&s.k!=='recur'||s.parallel)return null;const d=driven(s);if(!d)return null;let best=null;
 for(const x of d.names)for(const wild of [false,true]){
  const c=classes(s,x,d.B,{nodes:1200,limit:1n<<14n,wild});if(!c||!c.left||c.left.length)continue;
  // From here on each round leaves at most the share p of x.
  const p=(1+c.rate)/2,far=c.flat||!c.rate?c.q:BigInt(Math.ceil(Number(c.shift)/(p-c.rate)))+1n,N=c.q>far?c.q:far;if(N>1n<<14n)continue;
  const known=new Map(),size=v=>v<0n?-v:v,rounds=[];let C=0,ok=true,high=c.high;
  const lost=v=>c.stay.some(k=>k.side===(v<0n?-1n:1n)&&size(v)%k.M===k.r&&size(v)>=k.M*k.q0+k.r);
  for(let n=0n;n<=N&&ok;n++)for(const m of wild&&n?[n,-n]:[n]){
   let v=m,j=0,never=false;const seen=new Set();
   for(;;){
    if(v===null)break;if(lost(v)){never=true;break}if(size(v)<n&&known.has(v)){if(known.get(v)===null)never=true;break}
    // The same number twice: it comes back for ever.
    if(size(v)>high)high=size(v);
    if(seen.has(v)){never=true;const list=[...seen],i=list.indexOf(v);rounds.push(list.slice(i));break}seen.add(v);
    v=c.A.next(v);if(v===undefined){ok=false;break}if(v!==null)j++;if(j>5000||v!==null&&v<0n&&!wild){ok=false;break}
   }
   if(!ok)break;if(never){known.set(m,null);continue}j+=v===null?0:known.get(v);known.set(m,j);C=Math.max(C,j);
  }
  if(!ok)continue;
  const K=c.flat?c.J:Math.ceil(c.J/Math.log2(1/p)),r={x,linear:c.flat,K:BigInt(K),C:BigInt(C+c.J),floor:wild||c.A.floor(),wild,M:c.M,J:c.J,p:c.flat?1:p,from:N,steady:c.steady,rise:c.rise,high,stay:c.stay,rounds,small:known,A:c.A,all:!c.stay.length&&!rounds.length,
   // Every x from 1 up ends: none of them comes to a number below 0 before it falls, or to one that stays.
   plus:!c.crosses&&!c.stay.some(k=>k.side>0n)&&[...known].every(([n,j])=>n<1n||j!==null)};
  const rank=r=>(r.floor?4:0)+(r.linear?0:2)+(r.all?1:r.plus?.5:0);if(!best||rank(r)>rank(best))best=r;
 }
 settled_.set(s,best);return best;
}
const descent=s=>{const r=s.k==='while'?settle(s):null;return r&&r.all?r:null},grounded=s=>{const r=s.k==='while'?settle(s):null;return r&&!r.all&&r.plus?r:null};
/* ---- How many runs does a recursive function make? ----
   Where the inputs alone decide which calls a run makes, that number is a function of the
   inputs, and its rule can be read from the program: runs(n) = 1 + runs(n / 2) + runs(n - 1).
   It is exact also where no formula of powers and logs is. */
const show=e=>{
 const rank={'+':1,'-':1,'*':2,'/':2,'%':2},go=(e,r)=>{
  if(e.k==='num')return String(e.v);if(e.k==='name')return e.name;
  if(e.k==='logic'){const s=go(e.a,0)+' '+e.op+' '+go(e.b,0);return r?'('+s+')':s}
  if(e.k==='call')return e.name+'('+e.args.map(x=>go(x,0)).join(', ')+')';
  const q=rank[e.op]||0,s=go(e.a,q)+' '+e.op+' '+go(e.b,q+1);return q<r?'('+s+')':s;
 };return go(e,0);
};
const calls=(e,name,out=[])=>{if(!e||typeof e!=='object')return out;if(e.k==='call'&&e.name===name)out.push(e);for(const x of [e.a,e.b,...e.args||[]])if(x)calls(x,name,out);return out};
const swap=(e,at)=>e.k==='call'?{...e,args:e.args.map(x=>swap(x,at))}:e.k==='name'?at.get(e.name)||e:e.k==='binary'||e.k==='logic'?{...e,a:swap(e.a,at),b:swap(e.b,at)}:e;
const known=new WeakMap();
// The ways through one run: [the tests on the way, the arguments of its calls], or null.
function ways(fn){
 if(known.has(fn))return known.get(fn);known.set(fn,null);
 if(fn.fields||!fn.params.length||fn.params.some(p=>p.type!=='int'))return null;
 const out=[],Never={},pure=e=>{if(e.k==='num'||e.k==='name')return true;if(e.k==='binary'||e.k==='logic')return e.op!=='??'&&pure(e.a)&&pure(e.b);return e.k==='call'&&['min','max'].includes(e.name)&&e.args.every(pure)};
 // Numbers that come from calls have no formula, so nothing may be decided with them.
 const clean=(e,env)=>{if(![...every(e)].every(n=>env.get(n)!==null))throw Never;const x=swap(e,new Map([...env].filter(([,v])=>v)));if(!pure(x))throw Never;return x},every=(e,s=new Set())=>{if(e.k==='name')s.add(e.name);for(const x of [e.a,e.b,...e.args||[]])if(x)every(x,s);return s};
 const work=(e,env,list)=>{   // the calls in e, first to last
  if(e.k==='logic'&&calls(e.b,fn.name).length)throw Never;if(!['num','name','binary','logic','call'].includes(e.k))throw Never;
  if(e.k==='call'&&e.name===fn.name){if(e.args.some(a=>calls(a,fn.name).length))throw Never;list.push(e.args.map(a=>clean(a,env)));return}
  if(e.k==='call'&&!['min','max','bits'].includes(e.name))throw Never;
  for(const x of [e.a,e.b,...e.args||[]])if(x)work(x,env,list);
 };
 const raw=new Map();   // what a name stands for, calls included
 function walk(b,i,env,tests,list,rest,full=raw){
  for(;i<b.length;i++){
   const s=b[i];
   if(['let','var','set'].includes(s.k)){if(s.domain||s.floor!=null||s.ceiling!=null)throw Never;work(s.e,env,list);full=new Map(full).set(s.name,swap(s.e,full));let v=null;if(!calls(s.e,fn.name).length&&[...every(s.e)].every(n=>env.get(n)!==null)){v=swap(s.e,new Map([...env].filter(([,v])=>v)));if(!pure(v))v=null}env.set(s.name,v);continue}
   if(s.k==='return'||s.k==='recur'){work(s.e,env,list);out.push({tests,calls:list,value:swap(s.e,full)});if(out.length>16)throw Never;return}
   if(s.k==='if'){if(calls(s.e,fn.name).length)throw Never;const e=clean(s.e,env),more=[[b,i+1],...rest];for(const y of [true,false]){const body=y?s.yes:s.no;walk(body,0,new Map(env),[...tests,[e,y]],[...list],more,full)}return}
   throw Never;
  }
  if(!rest.length)throw Never;const [[c,j],...r]=rest;walk(c,j,env,tests,list,r,full);
 }
 try{walk(fn.body,0,new Map(),[],[],[])}catch(e){if(e!==Never)throw e;return null}
 // A loop in disguise: one call at most says nothing that a loop does not say.
 if(!out.some(w=>w.calls.length>1))return null;
 known.set(fn,out);return out;
}
const compute=(e,at)=>{   // whole numbers, as the program has them
 if(e.k==='num')return e.v;if(e.k==='name')return at.get(e.name);
 if(e.k==='logic')return e.op==='and'?compute(e.a,at)&&compute(e.b,at):compute(e.a,at)||compute(e.b,at);
 if(e.k==='call'){const xs=e.args.map(x=>compute(x,at));return xs.reduce((x,y)=>(e.name==='min')===(x<y)?x:y)}
 const a=compute(e.a,at),b=compute(e.b,at);
 switch(e.op){case '+':return a+b;case '-':return a-b;case '*':return a*b;case '/':return b?a/b:0n;case '%':return b?a%b:0n;case '<':return a<b;case '<=':return a<=b;case '>':return a>b;case '>=':return a>=b;case '==':return a===b;case '!=':return a!==b}
};
// The number of runs for these inputs, or null if it takes too long to find out.
function runs(fn,args,most=200000){
 const ws=ways(fn),memo=new Map(),stack=[args.slice()];if(!ws)return null;
 const id=xs=>xs.join();let left=most;
 while(stack.length){
  if(left--<0)return null;const xs=stack.at(-1),k=id(xs);if(memo.get(k)!==undefined&&memo.get(k)!==null){stack.pop();continue}
  const at=new Map(fn.params.map((p,i)=>[p.name,xs[i]])),w=ws.find(w=>w.tests.every(([e,y])=>compute(e,at)===y)),next=w.calls.map(c=>c.map(e=>compute(e,at))),open=next.filter(c=>memo.get(id(c))===undefined||memo.get(id(c))===null);
  if(!open.length){memo.set(k,next.reduce((s,c)=>s+memo.get(id(c)),1n));stack.pop();continue}
  if(open.some(c=>memo.get(id(c))===null))return null;   // it comes back to itself
  memo.set(k,null);stack.push(...open);
 }
 return memo.get(id(args));
}
/* What is known about that number.
   Two quantities p and q, where one call lowers p by 1 and the other q, until one of them is
   used up: 2 * choose(p + q, p) - 1 runs.
   One call on n - d and at least one on a part of n: n^Θ(log n), more than every power of n
   and less than every 2^(c * n). */
function closed(fn){
 const ws=ways(fn);if(!ws)return null;
 const ps=fn.params.map(p=>p.name),forms=[...ps.map(p=>({k:'name',name:p})),...ps.flatMap(a=>ps.filter(b=>b!==a).map(b=>({k:'binary',op:'-',a:{k:'name',name:a},b:{k:'name',name:b}})))];
 const inner=ws.filter(w=>w.calls.length),leaf=ws.filter(w=>!w.calls.length);
 const moved=(q,c)=>{const d=sum({k:'binary',op:'-',a:swap(q,new Map(ps.map((p,i)=>[p,c[i]]))),b:q});return d.size===0?0n:d.size===1&&d.has('')?d.get(''):null};
 if(inner.length===1&&inner[0].calls.length===2)for(const p of forms)for(const q of forms)if(p!==q){
  const [c,d]=inner[0].calls;if(moved(p,c)!==-1n||moved(q,c)!==0n||moved(p,d)!==0n||moved(q,d)!==-1n)continue;
  /* Calls are made exactly where p > 0 and q > 0: each test has to say one of the two, or
     say nothing more than that. */
  const parts=inner[0].tests.flatMap(function flat([e,y]){return e.k==='logic'&&(e.op==='and')===y?[...flat([e.a,y]),...flat([e.b,y])]:[[e,y]]}),says=([e,y])=>{   // m >= 1 or m != 0
   if(e.k!=='binary'||!inverse[e.op])return null;const op=y?e.op:inverse[e.op],up=['>','>='].includes(op),d=up?{k:'binary',op:'-',a:e.a,b:e.b}:{k:'binary',op:'-',a:e.b,b:e.a};
   if(op==='!='){for(const m of [p,q])for(const s of [1n,-1n]){const x=sum({k:'binary',op:'-',a:{k:'binary',op:'*',a:num(s),b:{k:'binary',op:'-',a:e.a,b:e.b}},b:m});if(!x.size)return [m,true]}return null}
   if(op==='==')return null;
   for(const m of [p,q]){const x=sum({k:'binary',op:'-',a:d,b:m});if(!x.size&&(op==='>'||op==='<')||x.size===1&&x.get('')===-1n&&(op==='>='||op==='<='))return [m,false]}
   return null;
  },said=parts.map(says);if(said.some(x=>!x)||![p,q].every(m=>said.some(x=>x[0]===m)))continue;
  const top={k:'binary',op:'+',a:p,b:q},whole=p.k==='binary'&&p.b===q||text(top)==='1*'+(q.k==='binary'?q.a.name:p.k==='binary'?p.a.name:''),n=whole?(q.k==='binary'?q.a.name:p.a.name):show(top);
  // With != the numbers have to begin at 0 or above.
  const small=p.k==='name'?p:q;return {kind:'choose',name:'choose('+n+', '+show(small)+')',twice:true,sizes:whole?[n]:[p.name,q.name],
   held:summed(fn,ws)&&{when:whole?small.name+' >= 64 and '+n+' == 2 * '+small.name:p.name+' >= 64 and '+q.name+' == '+p.name,least:whole?.0075:.03}};
 }
 if(ps.length===1){
  const n=ps[0],kind=e=>{const c=sum(e);if(c.get(n)===1n&&(c.size===1||c.size===2&&c.has('')))return c.get('')<0n?['less',-c.get('')]:null;
   if(e.k==='binary'&&e.op==='/'&&e.b.k==='num'&&e.b.v>1n){const a=sum(e.a);if(a.get(n)===1n&&(a.size===1||a.size===2&&a.has('')))return ['part',e.b.v]}return null},kinds=inner.map(w=>w.calls.map(c=>kind(c[0])));
  /* Every way goes on with n - d. The one with a part comes back again and again: either it is
     the only one, or a remainder of n decides, and n - d gets to all remainders. */
  const steps=kinds.map(k=>k.filter(x=>x?.[0]==='less')),d=steps[0]?.[0]?.[1],parts=kinds.map(k=>k.some(x=>x?.[0]==='part'));
  const turns=()=>{
   if(inner.length===1)return true;let m=1n;
   for(const w of inner)for(const [e] of w.tests){const s=e.a?.k==='binary'&&e.a.op==='%'&&e.a.a.k==='name'&&e.a.b.k==='num'&&e.b.k==='num';if(s){if(m!==1n&&m!==e.a.b.v)return false;m=e.a.b.v}else if(!(e.k==='binary'&&(e.a.k==='name'&&e.b.k==='num'||e.a.k==='num'&&e.b.k==='name')))return false}
   if(m<2n||m>64n||gcd(d,m)!==1n)return false;
   for(let i=0n;i<m;i++){const at=new Map([[n,(1n<<80n)+i]]),k=inner.findIndex(w=>w.tests.every(([e,y])=>compute(e,at)===y));if(k<0)return false;if(parts[k])return true}
   return false;
  };
  if(leaf.length&&kinds.every(k=>k.every(Boolean))&&steps.every(s=>s.length===1&&s[0][1]===d)&&parts.some(Boolean)&&turns()){
   const first=inner.every((w,i)=>kinds[i].findIndex(k=>k[0]==='less')===0),last=inner.every((w,i)=>kinds[i].at(-1)[0]==='less'),J=Math.max(...kinds.map(k=>k.length)),K=Math.max(1,...ws.flatMap(w=>w.tests).flatMap(([e])=>[...constants(e)])),k=Math.max(...kinds.flat().filter(x=>x[0]==='part').map(x=>Number(x[1]))),m=Math.max(1,...ws.flatMap(w=>w.tests).flatMap(([e])=>[...constants(e,true)]));
   const down=inner.every(w=>w.calls.every(([c])=>c.op!=='/'||(sum(c.a).get('')||0n)<=0n));
   /* T(n) >= n / (4*m*d) * T(n / (4*k)): half of the numbers from n down are above n / 2, and one
      in m of them asks for a part. Every such number of bits is held while n - d goes on. */
   const bits=L=>{let s=0;for(let l=L-1;l>Math.log2(16*k*K*m*Number(d));l-=Math.log2(4*k))s+=Math.max(0,l-Math.log2(4*m*Number(d)));return s};
   let c=Infinity;for(let L=7;L<4000;L++)c=Math.min(c,Math.max(1,bits(L-1-Math.ceil(Math.log2(2*k)))/Math.max(64,4*L))/L);
   return {kind:'between',name:'runs('+n+')',growth:n+'^\u0398(log '+n+')',length:'2^\u0398(digits('+n+')^2)',sizes:[n],...down?{digits:Math.ceil(Math.log2((J+2)*(1+K)))+2}:{},first,
    held:first?{when:n+' >= 64',least:.4/Number(d)/m}:last&&summed(fn,ws)&&{when:n+' >= 64',least:.4*c/Number(d)/m}};
  }
 }
 return null;
}
// The rule in words: runs(n) = 1 + runs(n / 2) + runs(n - 1), or 1 when n < 2.
function rule(fn){
 const ws=ways(fn);if(!ws)return null;const ps=fn.params.map(p=>p.name),say=e=>{const s=sum(e),c=s.get('');return e.k==='binary'&&[...s.keys()].every(m=>!/[[?*]/.test(m))?([...s].filter(([m])=>m).map(([m,v],i)=>(v<0n?i?' - ':'-':i?' + ':'')+(v===1n||v===-1n?'':(v<0n?-v:v)+' * ')+m).join('')+(c?(c<0n?' - '+-c:' + '+c):'')||'0'):show(e)};
 const test=([e,y])=>{if(y)return show(e);if(e.k==='logic')return test([e.a,false])+(e.op==='and'?' or ':' and ')+test([e.b,false]);return show({...e,op:inverse[e.op]||e.op})};
 // Of two ways with the same calls, the second need not say that the first was not taken.
 const short=(w,same)=>w.tests.filter(([e,y],i)=>!same.some(v=>v!==w&&v.tests.length===i+1&&v.tests[i][0]===e&&v.tests[i][1]!==y&&v.tests.slice(0,i).every(([f,z],j)=>f===w.tests[j][0]&&z===w.tests[j][1])));
 const line=w=>[...w.calls.map(c=>'runs('+c.map(say).join(', ')+')')],many=w=>{const m=new Map();for(const x of line(w))m.set(x,(m.get(x)||0)+1);return ['1',...[...m].map(([x,k])=>(k>1?k+' ':'')+x)].join(' + ')};
 const sets=new Map();for(const w of ws){const k=many(w);sets.set(k,[...sets.get(k)||[],w])}
 const groups=new Map([...sets].map(([k,list])=>[k,list.map(w=>short(w,list).map(test).join(' and '))]));
 const list=[...groups].sort((a,b)=>b[0].length-a[0].length);
 return 'runs('+ps.join(', ')+') = '+list.map(([k,t],i)=>i?k+' when '+(t.length>2?'otherwise':t.join(' or ')):list.length===2?k:k+' when '+t.join(' or ')).join(', or ');
}
// The least number of steps in one run: each operation, test, call and return is one.
function cheapest(fn){
 const ops=e=>!e?0:e.k==='binary'?1+ops(e.a)+ops(e.b):e.k==='logic'?ops(e.a):e.k==='call'?1+e.args.reduce((s,x)=>s+ops(x),0):0;
 const go=b=>{let s=0;for(const x of b){if(x.k==='return'||x.k==='recur')return [s+1+ops(x.e),true];if(x.k==='if'){const [y,p]=go(x.yes),[n,q]=go(x.no);s+=1+ops(x.e);const ends=[];if(p&&q)return [s+Math.min(y,n),true];s+=p?0:q?0:Math.min(y,n);if(p||q){const rest=go(b.slice(b.indexOf(x)+1)),other=(p?n:y)+rest[0];return [s+Math.min(p?y:n,other),true]}}else s+=1+ops(x.e)}return [s,false]};
 return go(fn.body)[0];
}
// The numbers in a test, or only those that it divides by.
const constants=(e,below=false,out=new Set())=>{if(e.k==='num'&&!below)out.add(Math.abs(Number(e.v)));if(below&&e.op==='%'&&e.b.k==='num')out.add(Number(e.b.v));for(const x of [e.a,e.b])if(x)constants(x,below,out);return out};
// Does a run return the sum of what its calls return, and at least 1 if it makes none? Then the result is no less than the runs without a call.
const summed=(fn,ws)=>ws.every(w=>{const parts=[];(function flat(e){if(e.k==='binary'&&e.op==='+'){flat(e.a);flat(e.b)}else parts.push(e)})(w.value);
 const own=parts.filter(e=>e.k==='call'&&e.name===fn.name),rest=parts.filter(e=>!own.includes(e));return own.length===w.calls.length&&rest.every(e=>e.k==='num'&&e.v>=0n)&&(own.length>0||rest.some(e=>e.v>=1n))});
/* Is what a run returns at most as large as what its calls return, taken together, and some
   inputs and constants? Then the answer is these: names, once for each time, and a number. */
function spread(fn){
 const ws=ways(fn);if(!ws)return null;const Never={},all={names:new Map(),c:1n};
 const size=e=>{   // calls and names, with how often each counts
  if(e.k==='num')return {calls:new Map(),names:new Map(),c:e.v<0n?-e.v:e.v};
  if(e.k==='name')return {calls:new Map(),names:new Map([[e.name,1]]),c:0n};
  if(e.k==='call'&&e.name===fn.name)return {calls:new Map([[e,1]]),names:new Map(),c:0n};
  const two=e.k==='call'&&['min','max'].includes(e.name)?e.args:e.k==='binary'&&'+-'.includes(e.op)?[e.a,e.b]:null;if(!two)throw Never;
  const [x,y]=two.map(size),sum=e.k==='binary',mix=(a,b)=>{const out=new Map(a);for(const [k,v] of b)out.set(k,sum?(out.get(k)||0)+v:Math.max(out.get(k)||0,v));return out};
  return {calls:mix(x.calls,y.calls),names:mix(x.names,y.names),c:sum?x.c+y.c:x.c>y.c?x.c:y.c};
 };
 try{for(const w of ws){const x=size(w.value);if([...x.calls.values()].some(v=>v>1))return null;for(const [n,v] of x.names)all.names.set(n,Math.max(v,all.names.get(n)||0));if(x.c>all.c)all.c=x.c}}catch(e){if(e!==Never)throw e;return null}
 return all;
}
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
const binomial=(n,k)=>{if(k<0n||k>n)return 1n;if(k>n-k)k=n-k;if(k>5000n)return null;let r=1n;for(let i=1n;i<=k;i++)r=r*(n-k+i)/i;return r};
// The value of a name such as choose(a + b, a) or runs(n).
function named(name,fn,args){
 const m=/^(runs|choose)\((.*)\)$/.exec(name);if(!m)return null;
 if(m[1]==='runs')return runs(fn,args);
 const at=n=>args[fn.params.findIndex(p=>p.name===n)],[n,k]=m[2].split(', ').map(t=>t.split(/ (?=[+-] )/).reduce((s,x)=>x[0]==='+'?s+at(x.slice(2)):x[0]==='-'?s-at(x.slice(2)):at(x),0n));return binomial(n,k);
}
return {affine,driven,classes,settle,descent,grounded,sift,sieves,chain,linked,even,mirrored,flat,alike,circuit,roots,text,spread,ways,runs,closed,rule,cheapest,named,show};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Theory;
