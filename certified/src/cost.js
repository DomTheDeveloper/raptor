/* How much time and memory does a function need? The answer is a formula in the sizes
   of the inputs, such as 7*n + 4 steps, that holds for every input. A claim such as
     def digits(n: int) -> int time O(log n) space O(1):
   is accepted only if that formula stays below a fixed multiple of the claim.
   One step is one operation on numbers that fit a word. A word has 64 bits, or four
   times the bits of the largest input if that is more. Longer numbers take more steps:
   adding takes one for each word, multiplying one for each pair of words.
   Memory is counted in words, without the inputs.
   relations.js proves how fast each loop gets to its end. This file adds it all up. */
const Cost=(()=>{
'use strict';
const node=typeof module!=='undefined'&&module.exports;
const Rel=node?require('./relations.js'):Relations,Below=()=>node?require('./least.js'):Least,Known=node?require('./theory.js'):Theory,Beyond=()=>node?require('./frontier.js'):Frontier,Trap=()=>node?require('./fate.js'):Fate,Ahead=()=>node?require('./predict.js'):Prediction;
let EFFORT=3000000,FREE=false,ENDING=false;   // ENDING: only runs that end count.  FREE: a loop without a limit has trips(line) trips
class Unknown extends Error{constructor(line,message){super(message);this.line=line}}
const stop=(line,message)=>{throw new Unknown(line,message)};

/* ---- Formulas ----
   A sum of terms c * n^a * log(n)^b * 2^(e*n) ..., each with c > 0. The size n of a
   number x is max(1, |x|), so every factor is at least 1. log(n) is the number of binary
   digits of n, also at least 1. So a term never shrinks when a factor is put to it. */
const key=m=>[...m].map(([n,[a,b,e]])=>n+'^'+a+'^'+b+'^'+e).join('*');
const trim=x=>Math.abs(x*1e3-Math.round(x*1e3))<1e-7?Math.round(x*1e3)/1e3:Math.round(x*1e9)/1e9,said=x=>Math.ceil(x*1000-1e-4)/1000;   // log2(3) and the like, shown with three decimals
function mono(entries){return new Map(entries.filter(([,p])=>p[0]||p[1]||p[2]).map(([n,p])=>[n,p.map(trim)]).sort((x,y)=>x[0]<y[0]?-1:1))}
const formula=list=>{const out=new Map();for(const [c,m] of list)if(c>0n){const k=key(m),old=out.get(k);out.set(k,{c:c+(old?old.c:0n),m})}return out};
const con=c=>formula([[BigInt(c),mono([])]]),zero=new Map(),one=con(1);
const size=n=>formula([[1n,mono([[n,[1,0,0]]])]]);
const sum=(...xs)=>formula(xs.flatMap(x=>[...x.values()].map(t=>[t.c,t.m])));
const joined=(x,y)=>{const out=new Map(x);for(const [n,[a,b,e]] of y){const p=out.get(n)||[0,0,0];out.set(n,[p[0]+a,p[1]+b,p[2]+e])}return mono([...out])};
const pair=(x,y)=>formula([...x.values()].flatMap(s=>[...y.values()].map(t=>[s.c*t.c,joined(s.m,t.m)])));
const product=(...xs)=>xs.reduce(pair);
const up=(c,k)=>(c+k-1n)/k;
const divided=(x,k)=>k===1n?x:formula([...x.values()].map(t=>[up(t.c,k),t.m]));
// Not below either of the two.
const most=(x,y)=>{if(x===y)return x;const out=new Map(x);for(const [k,t] of y){const o=out.get(k);if(!o||o.c<t.c)out.set(k,t)}return out};
const total=x=>[...x.values()].reduce((s,t)=>s+t.c,0n);
const digits=c=>BigInt(c.toString(2).length);
const constant=x=>x.size===0?0n:x.size===1&&x.has('')?x.get('').c:null;
const less=(x,k)=>{const c=x.get('')?.c??0n,out=new Map(x);out.delete('');if(c>k)out.set('',{c:c-k,m:mono([])});return out};
// The number of binary digits of any number up to x.
function logarithm(x){
 const c=constant(x);if(c!==null)return con(digits(c>0n?c:1n));
 const peak=new Map();for(const t of x.values())for(const [n,p] of t.m){const o=peak.get(n)||[0,0,0];peak.set(n,o.map((v,i)=>Math.max(v,p[i])))}
 const k=total(x);
 return formula([[k===1n?0n:digits(k-1n),mono([])],...[...peak].flatMap(([n,[a,b,e]])=>[[BigInt(Math.ceil(Math.max(0,a))+Math.ceil(Math.max(0,b))),mono([[n,[0,1,0]]])],[BigInt(Math.ceil(e)),mono([[n,[1,0,0]]])]])]);
}
/* The digits of the digits: 'log n' stands for the number of digits of n, and its own digits
   are log log n. No size is an exponent here, or the digits are taken once. */
const LOG='log ',isLog=n=>n.startsWith(LOG),inner=n=>isLog(n)?n.slice(LOG.length):n;
function twice(x){
 const l=logarithm(x);if([...l.values()].some(t=>[...t.m].some(([n,p])=>p[0]||p[2]||/[ \u00a7(]/.test(n))))return logarithm(l);
 const k=total(l),ns=new Set([...l.values()].flatMap(t=>[...t.m.keys()]));
 return formula([[k===1n?0n:digits(k-1n),mono([])],...[...ns].map(n=>[1n,mono([[LOG+n,[0,1,0]]])])]);
}
// Not below x, with log n in the place of log log n.
const once=x=>formula([...x.values()].map(t=>[t.c,[...t.m].reduce((m,[n,p])=>joined(m,isLog(n)?mono([[inner(n),[0,Math.max(0,p[0])+Math.max(0,p[1]),0]]]):mono([[n,p]])),mono([]))]));
const real=c=>{const x=Number(c);return Number.isFinite(x)?x:null};
// A power that need not be whole. t terms: (x1 + ... + xt)^p <= t^max(0,p-1) * (x1^p + ... + xt^p).
function power(x,p){
 const spread=p>1?Math.pow(x.size,p-1):1,out=[];
 for(const t of x.values()){const c=real(t.c),r=c===null?null:Math.pow(c,p)*spread;if(r===null||!(r<1e15))return null;out.push([BigInt(r<1e6&&Number.isInteger(r)?r:Math.ceil(r*(1+1e-9))),mono([...t.m].map(([n,q])=>[n,q.map(v=>v*p)]))])}
 return formula(out);
}
// k^x, where x is a sum of sizes and a constant.
function exponential(k,x){
 const l=Math.log2(k);let c=1n;const m=[];
 for(const t of x.values()){
  if(!t.m.size){if(t.c>4096n)return null;c=BigInt(k)**t.c;continue}
  const [[n,[a,b,e]]]=t.m;if(t.m.size>1||a!==1||b||e||t.c>1000n)return null;
  m.push([n,[0,0,Number(t.c)*l]]);
 }
 return formula([[c,mono(m)]]);
}
/* Does a fixed multiple of y cover x? Term by term and size by size: 2^n beats every
   power of n, and a power beats every log. */
// Every name of both counts: n / log m does not cover n.
const below=(x,y)=>[...new Set([...x.keys(),...y.keys()].map(inner))].every(n=>{const [a,b,e]=x.get(n)||[0,0,0],[A,B,E]=y.get(n)||[0,0,0],l=x.get(LOG+n)?.[1]||0,L=y.get(LOG+n)?.[1]||0;return e<E||e===E&&(a<A||a===A&&(b<B||b===B&&l<=L))});
function covers(claim,x){
 const list=[...claim.values()].map(t=>t.m);
 // p*q <= p*p + q*q, so the middle of two terms is covered as well.
 const middle=list.flatMap((a,i)=>list.slice(i+1).map(b=>joined(new Map([...a].map(([n,p])=>[n,p.map(v=>v/2)])),new Map([...b].map(([n,p])=>[n,p.map(v=>v/2)])))));
 return [...x.values()].filter(t=>![...list,...middle].some(m=>below(t.m,m)));
}
// Only what matters when the sizes grow.
const leading=x=>{const ts=[...x.values()];return ts.filter((t,i)=>!ts.some((u,j)=>i!==j&&below(t.m,u.m)&&(!below(u.m,t.m)||j<i)))};
// A power like 1/3 is written as such.
const ratio=a=>{for(let q=1;q<13;q++){const p=Math.round(a*q);if(p&&Math.abs(a-p/q)<3e-9)return [p,q]}return null};
const raised_=a=>{const r=ratio(a);return !r||r[1]===2||r[1]===4||r[1]===5||r[1]===10?said(a):r[1]===1?String(r[0]):'('+r[0]+'/'+r[1]+')'};
function term(m,c=1n){
 const powers=[],logs=[],under=[];
 for(const [n,[a,b,e]] of m){
  const spaced=/ /.test(n)&&!isLog(n),word=/ /.test(n)&&!/^\w+\(/.test(n)&&(a!==1||e||c!==1n)?'('+n+')':n;
  if(e)powers.push(e===1?'2^'+word:said(Math.pow(2,e))+'^'+word);
  if(a)powers.push(a===1?word:a===.5?'sqrt('+n+')':word+'^'+raised_(a));
  if(b<0)under.push(b===-1?'log '+(spaced?'('+n+')':n):'log('+n+')^'+-b);
  if(b>0)logs.push(b===1?'log '+(spaced?'('+n+')':n):'log('+n+')^'+b);
 }
 const parts=[...powers.map((x,i)=>/ - /.test(x)&&powers.length+logs.length>1&&x[0]!=='('?'('+x+')':x),...logs];
 return (parts.join(' * ').replace(/ \* log /g,' log ')||(under.length?'1':''))+under.map(x=>' / '+x).join('');
}
const weight=m=>[...m].reduce((s,[n,[a,b,e]])=>s+(isLog(n)?b*.6:a*40+b*5+e*1e9),0);
const order=ts=>[...ts].sort((x,y)=>weight(y.m)-weight(x.m)||(key(x.m)<key(y.m)?-1:1));
const show=x=>order(x.values()).map(t=>{const m=term(t.m,t.c);return !m?String(t.c):t.c===1n?m:t.c+(/^[\d]/.test(m)?' * ':' ')+m}).join(' + ')||'0';
const big=x=>'O('+(order(leading(x)).map(t=>term(t.m)||'1').join(' + ')||'1')+')';
// A formula at given sizes, rounded up. Tests compare it with real runs.
const evaluate=(x,at)=>{let s=0;for(const t of x.values()){let v=Number(t.c);for(const [n,[a,b,e]] of t.m){const z=isLog(n)?digits(at(inner(n))):at(n);v*=Math.pow(Number(z),a)*Math.pow(Number(digits(z)),b)*Math.pow(2,e*Number(z))}s+=v}return s};
/* The largest value of a formula when every input stays in its range, as a whole number, or
   null if an input it speaks of has no range. Each factor is replaced by its own largest
   value. Between two powers of two the number of digits stays the same, and there each
   factor only rises or only falls, so the ends of these stretches are enough. */
function worst(x,reach){
 let all=0n;
 for(const t of x.values()){
  let whole=t.c,part=1;
  for(const [n,[a,b,e]] of t.m){
   let r=reach(inner(n));if(!r)return null;if(isLog(n))r=r.map(digits);
   const [L,H]=r,at=[L,H];for(let p=1n;p<=H;p*=2n)for(const z of [p-1n,p])if(z>L&&z<H)at.push(z);
   if(e>0&&H>4000n)return null;
   // Where one factor rises while another falls, both take their largest value.
   const groups=a*e<0?[[a,b,0],[0,0,e]]:[[a,b,e]];
   for(const [a,b,e] of groups){
    if([a,b,e].every(k=>k>=0&&Number.isInteger(k)))whole*=H**BigInt(a)*digits(H)**BigInt(b)<<BigInt(e)*H;
    else{const y=Math.max(...at.map(z=>Math.pow(Number(z),a)*Math.pow(Number(digits(z)),b)*Math.pow(2,e*Number(z))));if(!Number.isFinite(y))return null;part*=y*(1+1e-9)}
   }
  }
  if(part!==1){const m=Math.ceil(part*2**40);if(!Number.isFinite(m))return null;whole=(whole*BigInt(m)>>40n)+1n}
  all+=whole;
 }
 return all;
}
// The ranges of the names in a formula, as sizing measures them.
const reaches=(f,decl)=>n=>{
 const p=x=>{const q=f.params.find(p=>p.name===x);return q&&decl(q)},l=/^(len|largest)\((.*)\)$/.exec(n),one=z=>z>1n?z:1n,abs=z=>z<0n?-z:z;
 const span=(lo,hi)=>lo==null||hi==null?null:[one(lo>0n?lo:hi<0n?-hi:1n),one(abs(lo)>abs(hi)?abs(lo):abs(hi))];
 if(/^(runs|choose|trips)\(/.test(n))return null;
 if(n.includes(' - ')){const [x,y]=n.split(' - ').map(p);return x?.hi==null||y?.lo==null?null:[1n,one(x.hi-y.lo)]}
 if(l){const d=p(l[2]);if(!d)return null;if(l[1]==='len'){const most=d.exact??d.cap;return most==null?null:[d.exact!=null?one(BigInt(d.exact)):1n,one(BigInt(most))]}return d.t?.startsWith?.('text')?[1n,255n]:d.cells?span(...d.cells):null}
 const d=p(n);return d&&span(d.lo,d.hi);
};
const commas=n=>n<10n**15n?String(n).replace(/\B(?=(\d{3})+$)/g,','):String(n)[0]+'.'+String(n).slice(1,3)+' * 10^'+(String(n).length-1);
/* How many bits has a word for these inputs? 64, or four times the digits of the largest one if
   that is more. null if an input has no range. */
function wide(f,decl){
 let top=0n;const see=v=>{const a=v<0n?-v:v;if(a>top)top=a};
 for(const p of f.params){const d=decl(p),some=d.t==='int'?[d.lo,d.hi]:d.t.startsWith('text')?[0n,d.exact??d.cap]:[...d.cells||[null],d.exact??d.cap];if(some.some(v=>v==null))return null;some.forEach(v=>see(BigInt(v)))}
 return Math.max(64,4*top.toString(2).length);
}
const bytes=(w,bits)=>{const b=(BigInt(bits)*w+7n)/8n;return b<10000n?commas(b)+' bytes':b<10000000n?commas((b+1023n)/1024n)+' KiB':commas((b+1048575n)/1048576n)+' MiB'};
// Of two limits that both hold, the one that is lower for large sizes. Any choice is right.
let ROOM=null;    // the ranges of the inputs of the function that is looked at
let REACH=null;   // the ranges of the inputs, when a number is wanted and not a formula
function lower(x,y){
 if(!x||!y)return x||y;
 if(x===y)return x;
 if(REACH){const p=worst(x,REACH),q=worst(y,REACH);if(p!==null&&q!==null&&p!==q)return p<q?x:y}
 const c=constant(x),d=constant(y);if(c!==null&&d!==null)return c<=d?x:y;
 // The room of an array is a number as well. The lengths of the inputs say more, if they do not lead much further.
 if(ROOM&&(c!==null||d!==null)){const [k,z]=c!==null?[c,y]:[d,x];if([...z.values()].every(t=>[...t.m.keys()].every(n=>inner(n).startsWith('len(')))){const w=worst(z,ROOM);if(w!==null&&w<=4n*k)return z}}
 const w=z=>Math.max(...[...z.values()].map(t=>weight(t.m)),0),p=w(x),q=w(y);
 if(p!==q)return p<q?x:y;
 // The same in the largest term: v + sqrt(h) is better than v + h.
 const all=z=>{const by=new Map();for(const t of z.values())if(t.m.size===1){const [n]=t.m.keys();by.set(n,Math.max(by.get(n)??0,weight(t.m)))}return [...by.values()].sort((a,b)=>b-a)},u=all(x),v=all(y);
 for(let i=0;i<Math.max(u.length,v.length);i++)if((u[i]||0)!==(v[i]||0))return (u[i]||0)<(v[i]||0)?x:y;
 return total(x)<=total(y)?x:y;
}

/* ---- Numbers ----
   hi is not below x when x is positive, lo is not below -x when x is negative. bits is
   not below its number of digits, used where the number itself has no formula. far says
   how far x is from where another number X stood when a trip began: x <= max(X + u, c) and
   -x <= max(-X + d, b), for the four parts u, c, d, b of an entry. of is the name of the
   input that x still is. */
const Z=(hi,lo,bits,more)=>({hi,lo,bits,...more});
const exact=v=>Z(con(v>0n?v:0n),con(v<0n?-v:0n),null,{is:v});
const nothing=()=>Z(null,null,null);
const plus=(x,y)=>x&&y?sum(x,y):null,times=(x,y)=>x&&y?product(x,y):x&&!x.size||y&&!y.size?zero:null,peak=(x,y)=>x&&y?most(x,y):null;
const length=v=>v.hi&&v.lo?{e:logarithm(most(v.hi,v.lo)),x:new Map()}:v.bits;
const tags=(a,b,f)=>{const out=new Map(a);for(const [k,v] of b)out.set(k,f(out.get(k)||0,v));return out};
/* Digits: at most e and those of the numbers in x, or at most alt, whichever is more. So a
   number that is kept above another one does not get the digits of both. */
const flat=l=>l&&l.alt?{e:most(l.e,l.alt),x:l.x}:l;
const wider=(p,q,more=zero)=>{
 if(!p||!q)return null;
 if(!p.x.size!==!q.x.size){const [a,b]=p.x.size?[p,q]:[q,p];return {e:sum(a.e,more),x:a.x,alt:sum(a.alt?most(a.alt,b.e):b.e,more)}}
 const alt=p.alt&&q.alt?most(p.alt,q.alt):p.alt||q.alt;return {e:sum(most(p.e,q.e),more),x:tags(p.x,q.x,Math.max),...alt?{alt:sum(alt,more)}:{}};
};
const longer=(p,q)=>{if(!p||!q)return null;const [a,b]=p.x.size?[p,q]:[q,p];if(a.alt&&!b.x.size)return {e:sum(a.e,b.e),x:a.x,alt:sum(a.alt,b.e)};p=flat(p);q=flat(q);return {e:sum(p.e,q.e),x:tags(p.x,q.x,(a,b)=>a+b)}};
const both_=(p,q)=>({e:most(p.e,q.e),x:tags(p.x,q.x,Math.max)});
const fardiff=(far,p,q)=>{const out=new Map();for(const [k,[u,c,d,b]] of far||[])out.set(k,[plus(u,p),plus(c,p),plus(d,q),plus(b,q)]);return out};
const start=()=>[zero,zero,zero,zero];
/* The entries of max(a, b), of min(a, b), or of a number that is one of the two. */
function either(a,b,up=true,down=true){
 const out=new Map();
 const side=(p,q,i,all,other)=>{   // p or q can be missing
  if(!all)return p&&p[i]?[p[i],p[i+1]]:q&&q[i]?[q[i],q[i+1]]:[null,null];
  if(p&&q)return p[i]&&q[i]?[most(p[i],q[i]),most(p[i+1],q[i+1])]:[null,null];
  const x=p||q,rest=p?b[other]:a[other];return x[i]&&rest?[x[i],most(x[i+1],rest)]:[null,null];
 };
 for(const k of new Set([...(a.far||new Map()).keys(),...(b.far||new Map()).keys()])){
  const p=a.far?.get(k),q=b.far?.get(k),e=[...side(p,q,0,up,'hi'),...side(p,q,2,down,'lo')];if(e[0]||e[2])out.set(k,e);
 }
 return out;
}
/* What a function returns, as a sum of what its own calls returned and a rest:
   x <= c1*R1 + ... + rest, where each R counts from 0 up. */
const linear=v=>v.lin||(v.hi?{calls:new Map(),rest:v.hi}:null);
const mix=(a,b,f,g)=>{if(!a.lin&&!b.lin)return {};const x=linear(a),y=linear(b);return x&&y?{lin:{calls:tags(x.calls,y.calls,f),rest:g(x.rest,y.rest)}}:{}};
function unite(a,b){
 if(!a||!b||a===b)return a||b;
 return Z(peak(a.hi,b.hi),peak(a.lo,b.lo),wider(length(a),length(b)),{far:either(a,b),...mix(a,b,Math.max,most),...a.is!==undefined&&a.is===b.is?{is:a.is}:{},...a.of&&a.of===b.of?{of:a.of}:{}});
}
const positive=v=>v.lo&&!v.lo.size;
function arithmetic(op,a,b,same){
 if(a.is!==undefined&&b.is!==undefined&&'+-*'.includes(op))return exact(op==='+'?a.is+b.is:op==='-'?a.is-b.is:a.is*b.is);
 if(op==='-')b=Z(b.lo,b.hi,b.bits,{far:new Map(),back:true});
 if(op==='+'||op==='-'){
  const far=fardiff(a.far,b.hi,b.lo);if(!b.back)for(const [k,v] of fardiff(b.far,a.hi,a.lo))if(!far.has(k))far.set(k,v);
  return Z(plus(a.hi,b.hi),plus(a.lo,b.lo),wider(length(a),length(b),one),{far,...mix(a,b,(x,y)=>x+y,sum)});
 }
 if(op==='*'){
  // Twice a result counts like the results of two calls.
  const [c,x]=a.is>0n?[a.is,b]:[b.is,a],more=c>0n&&x.lin?{lin:{calls:tags(new Map(),x.lin.calls,(_,n)=>n*Number(c)),rest:product(x.lin.rest,con(c))}}:{};
  if(same)return Z(a.hi&&a.lo?product(most(a.hi,a.lo),most(a.hi,a.lo)):null,zero,longer(length(a),length(b)));
  return Z(plus(times(a.hi,b.hi),times(a.lo,b.lo)),plus(times(a.hi,b.lo),times(a.lo,b.hi)),longer(length(a),length(b)),more);
 }
 if(op==='/'){
  if(b.is>0n)return Z(a.hi&&divided(a.hi,b.is),a.lo&&divided(a.lo,b.is),length(a),{far:positive(a)?new Map([...a.far||[]].filter(([,[u]])=>u&&!u.size).map(([k,[u,c]])=>[k,[u,c,null,null]])):new Map(),...a.lin?{lin:a.lin}:{}});
  if(positive(b))return Z(a.hi,a.lo,length(a));
  const m=peak(a.hi,a.lo);return Z(m,m,length(a));
 }
 // A remainder is smaller than the divisor, and has no more digits than the number.
 const m=peak(b.hi,b.lo),n=peak(a.hi,a.lo);
 if(positive(a))return Z(lower(m,a.hi),zero,length(a)||length(b));
 return Z(m,m,length(a)||length(b));
}
/* So many bits, in words. A word has 64 bits and four times the digits of each input, so
   n * log(n) bits fit in n / 4 words, and n bits in n / (4 * log(n)). */
const per=x=>formula([...x.values()].map(t=>{
 let c=0;for(const [n,[a,b,e]] of t.m)if((a+e>0||b>0)&&!n.includes(' - ')&&!n.includes('\u00a7')&&!isLog(n)&&!n.startsWith('trips(')&&(!c||(b>0?1e9:0)+a+e*9+b/9>c.w))c={n,w:(b>0?1e9:0)+a+e*9+b/9};
 return c?[up(t.c,4n),joined(t.m,new Map([[c.n,[0,-1,0]]]))]:[up(t.c,64n),t.m];
}));
/* m / log m for each part m of x. The log of a sum is at least that of each part, and for
   a product it is enough to take one of the sizes. */
const thin=x=>formula([...x.values()].map(t=>{let c=null;for(const [n,[a,b,e]] of t.m)if(a>=1&&b>=0&&e>=0&&!n.includes(' - ')&&!isLog(n)&&!n.includes('\u00a7')&&(!c||a>c.a))c={n,a};return [t.c,c?joined(t.m,new Map([[c.n,[0,-1,0]]])):t.m]}));
/* How many words does a number take? Inputs have at most a quarter of the bits of a word. */
const RESULTS='\u00a7results';
function words(v){
 if(v.is!==undefined)return con(up(digits(v.is<0n?-v.is:v.is),64n));
 const m=v.hi&&v.lo&&most(v.hi,v.lo);
 if(m&&![...m.values()].some(t=>[...t.m.values()].some(p=>p[2]))){
  if(!m.size)return one;
  const quarter=[...m.values()].reduce((s,t)=>Math.max(s,[...t.m].reduce((x,[n,[a,b]])=>x+(n===RESULTS?0:Math.ceil(a)+Math.ceil(b)),0)),0),results=[...m.values()].reduce((s,t)=>Math.max(s,Math.ceil(t.m.get(RESULTS)?.[0]||0)),0);
  // A difference of two inputs can be one bit longer than both.
  const wide=[...m.values()].reduce((s,t)=>Math.max(s,[...t.m].reduce((x,[n,[a,b]])=>x+(n.includes(' - ')?Math.ceil(a)+Math.ceil(b):0),0)),0);
  // log2 of the coefficients in sixty-fourths of a word, and a quarter for each size.
  return con(up(digits(total(m))+BigInt(quarter)*16n+BigInt(wide),64n)+3n*BigInt(results));
 }
 const l=length(v);
 return l&&!l.x.size?sum(one,per(l.e)):null;
}

let tagged=0;
const inverse={'<':'>=','<=':'>','>':'<=','>=':'<','==':'!=','!=':'=='};
const kids=s=>[s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)].filter(Array.isArray);
const every=(x,f)=>{if(Array.isArray(x))x.forEach(y=>every(y,f));else if(x&&typeof x==='object'&&!(x instanceof Map)){f(x);Object.values(x).forEach(y=>typeof y==='object'&&every(y,f))}};
function writes(body,out=new Set()){for(const s of body){if(['set','put'].includes(s.k))out.add(s.name);for(const i of s.e?.changes||[])out.add(s.e.args[i].name);kids(s).forEach(b=>writes(b,out))}return out}
const loops=(body,out=[])=>{for(const s of body){if(['while','for','forever'].includes(s.k))out.push(s);kids(s).forEach(b=>loops(b,out))}return out};
const plural=(x,word)=>show(x)+' '+word+(constant(x)===1n?'':'s');

/* One function of a checked program. find(name) gives the functions before it. given are
   the sizes of the arguments, if this is about a call. looked keeps what was proved about loops. */
function analyze(fn,find,decl,o={}){const old=ROOM;ROOM=reaches(fn,decl);try{return analyzed(fn,find,decl,o)}finally{ROOM=old}}
function analyzed(fn,find,decl,o){
 let r,e;try{r=analyze_(fn,find,decl,o)}catch(x){if(!(x instanceof Unknown))throw x;e=x}
 // As many steps for -n as for n: then the limits for n from 0 up hold for both.
 const g=!fn.even&&!(r&&o.enough?.(r))&&Known.mirrored(fn);
 if(g)try{const s=analyze_(g,find,decl,o);return !r||lower(r.time,s.time)===s.time?s:r}catch(x){if(!(x instanceof Unknown))throw x}
 if(r)return r;throw e;
}
function analyze_(fn,find,decl,{gaps=new Set(),enough,effort=3000000,looked=new Map()}={}){
 EFFORT=effort;
 // The second look at loops takes as long as the first, so it comes only when it can help.
 let r,e;
 try{r=follow(fn,find,decl,null,looked,gaps,1);if(enough?.(r))return r}catch(x){if(!(x instanceof Unknown))throw x;e=x}
 try{const s=follow(fn,find,decl,null,looked,gaps,2);return !r||lower(r.time,s.time)===s.time?s:r}catch(x){if(!(x instanceof Unknown))throw x;if(r)return r}
 const g=!fn.even&&Known.even(fn,find);if(g)try{return analyze(g,find,decl,{gaps,enough,effort,looked})}catch(x){if(!(x instanceof Unknown))throw x}
 throw e;
}
/* The proof that whole classes of inputs halt, because each comes to a point that a smaller
   number passes through, also says how soon: a round for every number at most, or one for
   each digit where the smaller number is at most a fixed share. */
const paces=[new WeakMap(),new WeakMap()];
function ahead(fn){
 const known=paces[Number(ENDING)];if(fn.params.length!==1||fn.even)return null;if(known.has(fn))return known.get(fn);
 let r=null;const p=Ahead().predict(fn,undefined,{halts:!ENDING});
 if(p?.pace){let all=true;for(let a=p.from-p.period;a<=p.to+p.period;a++)if(p.says(a)==='never')all=false;
  const [a,b]=p.pace,hi=(x,y)=>x>y?x:y;r={all,x:fn.params[0].name,lin:hi(a.lin,b.lin),log:hi(a.log,b.log),c:hi(a.c,b.c),tops:new Map()};
  for(const m of [a.high,b.high])for(const [x,[k,c]] of m){const o=r.tops.get(x)||[0n,0n];r.tops.set(x,[hi(o[0],k),hi(o[1],c)])}}
 known.set(fn,r);return r;
}
function follow(fn,find,decl,given,looked,gaps,views){
 const signed=v=>fn.even&&!Array.isArray(v)?Z(peak(v.hi,v.lo),peak(v.hi,v.lo),v.bits):v;
 const output=name=>name===fn.name?fn:find(name);
 const own=e=>e.k==='call'&&e.name===fn.name;
 // Two looks at each loop: as it is, and from the state after its first trip.
 const had=looked.get(fn)||[],looks=[false,true].slice(0,views).map((peel,i)=>{if(had[i])return had[i];
  const f={...fn,pace:new Map(),effort:EFFORT,probe:undefined,spans:null,brief:true};
  const all=loops(fn.body);if(peel)for(const s of all)s.peel=true;
  try{const r=peel&&!all.length?null:Rel.analyze(f,fn.body,decl,output);return {pace:f.pace,r}}finally{for(const s of all)delete s.peel}
 });
 if(looks.length>had.length)looked.set(fn,looks);
 const report=[],roots=new Map(),lately=new Map();let quiet=given?.quiet?1:0;
 // What the calls of the function to itself look like.
 let self=null;
 const names=n=>/^len\((.*)\)$/.exec(n)?.[1];
 const read=(env,name)=>{
  const list=names(name);if(list)return env.get(list)?.count?Z(env.get(list).count,zero,null,constant(env.get(list).count)!==null?{is:constant(env.get(list).count)}:{}):nothing();
  const x=env.get(name);return x&&!x.count?x:nothing();
 };
 // The highest value of c + a1*x1 + ..., from the limits of each x.
 function highest(p,env,skip){
  let c=p.c,out=zero;const done=new Set();
  // gaps are the differences between inputs that the claim speaks of. One counts from 1 up, as every size.
  if(gaps.size)for(const [x,a] of p.t)for(const [y,b] of p.t)if(a>0n&&a===-b&&!done.has(x)&&!done.has(y)){
   const u=read(env,x).of,v=read(env,y).of,gap=u+' - '+v;if(u&&v&&gaps.has(gap)){done.add(x).add(y);out=sum(out,product(con(a),size(gap)))}
  }
  for(const [text,a] of p.t){
   if(text===skip||done.has(text))continue;
   const v=text.split(' * ').map(n=>read(env,n)).reduce((x,y)=>arithmetic('*',x,y));
   if(v.is!==undefined){c+=a*v.is;continue}
   const side=a>0n?v.hi:v.lo;if(!side)return null;
   out=sum(out,product(side,con(a>0n?a:-a)));
  }
  return c>=0n?sum(out,con(c)):less(out,-c);
 }
 // Trips of a loop, from what falls.
 function count(f,env){
  if(f.of){const xs=f.of.map(x=>count(x,env));return xs.every(Boolean)?sum(...xs):null}
  if(f.kind==='past'&&f.way==='few')return con(f.d);
  if(f.kind==='past'){   // the test is over at trip c * digits(S) + d, or root(S), or S
   const xs=f.of_.map(n=>{const v=read(env,n);return peak(v.hi,v.lo)});if(!xs.every(Boolean))return null;
   const S=sum(...xs),z=f.way==='log'?logarithm(S):f.way==='root'?power(S,.5):S;return z&&sum(product(con(f.c),z),con(f.d));
  }
  const m=highest(f.m,env);if(!m)return null;
  if(f.kind==='step')return divided(m,f.d);
  // d*t*(t-1)/2 is at most m + t*v, so t is at most 2v/d + sqrt(2m/d) + 2.
  if(f.kind==='throw'){const v=highest(f.speed,env),r=v&&power(divided(product(con(2n),most(m,zero)),f.d),.5);return r?sum(divided(product(con(2n),most(v,zero)),f.d),r,con(2n)):null}
  if(f.kind==='half')return logarithm(most(m,zero));
  if(f.kind==='beat')return product(con(f.beat),sum(logarithm(most(m,zero)),one));
  // x^2 or more after x in every trip, from 2 up, and before that at least one more each time: 0, 1, 2.
  if(f.kind==='square')return sum(twice(most(m,one)),con(2n));
  if(f.kind==='root'){const r=power(f.k?divided(most(m,zero),f.k):m,1/(f.p||2));return r&&sum(r,con(1n+(f.plus||0n)))}
  // At least 1 to begin with, and k/(k-1) times as much or as little each time.
  return f.k===2n?logarithm(m):sum(product(logarithm(m),con(f.k===3n?2:3)),one);
 }
 const best=list=>list.reduce((x,y)=>!x?y:!y?x:lower(x.n,y.n)===x.n?x:y,null);
 function trips(s,env,head){const r=limited(s,env,head);return !r&&FREE&&s.k!=='for'?{n:size('trips('+(s.self||s.line)+')')}:r}
 const ending_=s=>{if(s.k!=='while'||given)return null;const p=ahead(fn);return p&&(p.all||ENDING)?p:null};
 const falling=s=>ENDING?Known.settle(s):Known.descent(s)||looks[0].pace.get(s)?.plus&&Known.grounded(s)||null;
 function limited(s,env,head){
  if(s.k==='for'&&!s.from)return {n:con(s.count)};
  if(s.k==='for')return {n:env.get(s.from).count};
  // If there is a trip at all, the test holds at the start.
  if(s.k==='while'){env=when(s.e,env,true);head=head&&when(s.e,head,true)}
  const found=[];
  looks.forEach(({pace,r},peel)=>{
   const p=pace.get(s);
   if(!p){if(r&&r.idle(s))found.push({n:zero});return}
   if(p.idle){found.push({n:con(p.peeled?1:0)});return}
   if(p.few!==null){found.push({n:con(p.few)});return}
   if(p.none&&!p.falls.length){found.push({n:con(1+peel)});return}
   if(p.peeled&&!head)return;
   for(const f of p.falls){
    // m falls by i in every trip, and m is at most a*i + c at the start: at most a + c trips, as i >= 1.
    if(f.by&&f.kind==='step'&&!p.peeled){const a=f.m.t.find(([n])=>n===f.by)?.[1]||0n,r=highest({c:f.m.c,t:f.m.t.filter(([n])=>n!==f.by)},env);if(a>0n&&r)found.push({n:sum(con(a),r)})}
    const n=count(f,p.peeled?head:env);if(n)found.push({n:p.peeled?sum(n,one):n,by:f})}
  });
  // Newton's method. The number is positive, because the program divides by it.
  if(s.k!=='for')for(const f of Known.roots(s)){const at=head||env,from=f.late?at:env,x=read(from,f.x);if(x.hi&&positive(read(at,f.x))&&positive(read(env,f.n))){const k=count({kind:'shrink',m:{c:0n,t:[[f.x,1n]]},k:f.k},from);if(k)found.push({n:sum(k,con(f.more))})}}
  // Remainders: every second one is less than half of the one two before, whatever the signs.
  if(s.k==='while'&&s.body.length<12){const k=Below().hunt(s,find),x=k&&read(env,k),m=x&&peak(x.hi,x.lo);if(m)found.push({n:sum(m,con(67n)),hunt:k})}
  const l=Known.chain(s),fall=falling(s);
  if(fall){const x=read(env,fall.x),m=fall.wild?peak(x.hi,x.lo):x.hi;if(m&&(fall.floor||fall.plus&&!fall.all||positive(x)))found.push({n:sum(product(con(fall.K),fall.linear?m:logarithm(m)),con(fall.C)),fall})}
  if(l){const x=read(env,l.x),y=read(env,l.y),k=z=>peak(z.hi,z.lo);for(const [m,e] of [[k(y),0n],[k(x),1n]])if(m){const n=logarithm(m);found.push({n:sum(n,n,con(e))})}}
  const now=best(found);
  // Squares and cubes that are compared, and steps that grow: the prover for lower limits knows how far each number is after t trips.
  lately.delete(s);
  if(s.k==='while'&&!s.parallel&&(!now||now.by?.kind==='throw'||[...now.n.values()].some(t=>weight(t.m)>10))){
   const at=[...env].map(([n,v])=>[n,v.count?{list:constant(v.count)}:v.is!==undefined?{is:v.is}:{up:!!v.lo&&!v.lo.size,...v.of&&v.of!==n&&env.get(v.of)?.of===v.of&&env.get(v.of).is===undefined?{same:v.of}:{}}]),id=at.map(([n,v])=>n+(v.is??(v.up?'+':''))+(v.same||'')).join();
   let list=roots.get(s)?.get(id);if(!list){list=Below().count(spelled(s),at).filter(f=>f.p>1||f.by||f.beat||f.of||f.kind==='past'||!now||now.by?.kind==='throw');if(!roots.has(s))roots.set(s,new Map());roots.get(s).set(id,list)}
   lately.set(s,list);
   for(const f of list)if(!f.by){const n=count(f,env);if(n)found.push({n,by:f})}
   if(best(found)||!ending_(s))return best(found);
  }
  if(!now){const p=ending_(s),x=p&&read(env,p.x),m=x&&peak(x.hi,x.lo);if(m)return {n:sum(...p.lin?[product(con(p.lin),m)]:[],...p.log?[product(con(p.log),logarithm(m))]:[],con(p.c)),ahead:true}}
  return now;
 }
 /* The same loop, where a name in its test that was just set, and stays as it is, stands
    for what it was set to: let m = n / i and then while j < m. */
 // The name that x was set to just before the loop s, in a trip of the loop around it.
 function begun(around_,s,x){
  let r=null;for(const y of around_.body){if(y===s)return r;if(['let','var','set'].includes(y.k)&&y.name===x)r=y.e.k==='name'?y.e.name:null;else if(writes([y]).has(x)||r&&writes([y]).has(r))r=null}
  return null;
 }
 function spelled(s){
  const home=(function find(b){for(const x of b){if(x===s)return b;for(const y of kids(x)){const r=find(y);if(r)return r}}return null})(fn.body);if(!home)return s;
  const said=new Map(),lost=n=>{said.delete(n);for(const [k,e] of said){let has=false;every(e,x=>{if(x.k==='name'&&x.name===n)has=true});if(has)said.delete(k)}};
  const put=e=>{if(e.k==='name'&&said.has(e.name))return said.get(e.name);if(e.k==='binary'||e.k==='logic')return {...e,a:put(e.a),b:put(e.b)};return e};
  for(const x of home){
   if(x===s)break;
   for(const n of writes([x]))lost(n);
   if(x.k==='var'||x.k==='let'){lost(x.name);let pure=true;every(x.e,y=>{if(y.k&&!['name','num','binary'].includes(y.k))pure=false});if(pure&&x.e.k==='binary'&&x.e.op==='/')said.set(x.name,x.e);else if(pure&&x.e.k==='binary'&&!said.has(x.name))said.set(x.name,put(x.e))}
  }
  for(const n of writes(s.body))lost(n);
  return said.size?{...s,e:put(s.e)}:s;
 }
 let cost=zero,calls=zero,counting=false;const around=[],arrivals=[],sifts=[];let fixed_=null;
 const spend=x=>{if(!quiet)cost=sum(cost,x)},take=(v,line)=>{if(quiet)return zero;return words(v)||stop(line,'No limit was found for a number that grows here, so neither its size nor the time to work with it has a limit.')};
 let temporary=zero;
 function value(e,env){
  const v=worth(e,env);
  if(e.k==='binary'||e.k==='call')if(!quiet&&!Array.isArray(v)&&v.hi!==undefined)temporary=sum(temporary,words(v)||zero);
  return v;
 }
 function range(p,v){   // the declared range, where nothing better is known
  if(p?.type!=='int')return v;   // a record has its numbers one by one
  const d=decl(p);
  const hi=v.hi??(d.hi===null?null:con(d.hi>0n?d.hi:0n)),lo=d.lo!==null&&d.lo>=0n?zero:v.lo??(d.lo===null?null:con(-d.lo));
  return Z(hi,lo,v.bits,{far:v.far,...v.is!==undefined?{is:v.is}:{},...v.of?{of:v.of}:{},...v.lin?{lin:v.lin}:{}});
 }
 function worth(e,env){
  switch(e.k){
   case 'num':return exact(e.v);
   case 'known':return typeof e.value==='bigint'?exact(e.value):nothing();
   case 'name':{const v=env.get(e.name);return !v||v.count?nothing():v}
   case 'any':return e.small?Z(one,one,null):nothing();
   case 'prop':return value(e.a,env);
   case 'index':{value(e.index,env);spend(one);return env.get(e.name)?.holds||nothing()}
   case 'logic':{value(e.a,env);value(e.b,env);return Z(one,zero,null)}
   case 'record':return e.args.map(a=>value(a,env));
   case 'binary':{
    const a=value(e.a,env),b=value(e.b,env);
    if(e.op==='??')return unite(a,b);
    if(inverse[e.op]){spend(most(take(a,e.line),take(b,e.line)));return Z(one,zero,null)}
    const v=arithmetic(e.op,a,b,e.op==='*'&&e.a.k==='name'&&e.b.k==='name'&&e.a.name===e.b.name);
    spend('+-'.includes(e.op)?most(most(take(a,e.line),take(b,e.line)),take(v,e.line)):product(take(a,e.line),take(b,e.line)));
    // A number that is wrapped on purpose stays in its type after the next remainder.
    return v;
   }
   case 'call':{
    if(e.name==='error'){spend(one);return nothing()}
    if(e.name==='len'){spend(one);return read(env,'len('+e.args[0].name+')')}
    // Of a list, a function sees the elements below its length.
    const xs=e.args.map(a=>{const x=['name','part'].includes(a.k)&&env.get(a.name);return !x?.count?value(a,env):a.k==='part'?{...x,count:read(env,a.top).hi||x.count}:x});
    if(own(e))return again(e,xs,env);
    const g=find(e.name);
    if(g)return used(g,e,xs,env);
    if(e.name==='min'||e.name==='max'){
     const [a,b]=xs;spend(sum(one,most(take(a,e.line),take(b,e.line))));
     return e.name==='min'?Z(lower(a.hi,b.hi),peak(a.lo,b.lo),wider(length(a),length(b)),{far:either(a,b,false,true),...a.lin||b.lin?{lin:a.lin||b.lin}:{}}):Z(peak(a.hi,b.hi),lower(a.lo,b.lo),wider(length(a),length(b)),{far:either(a,b,true,false),...mix(a,b,Math.max,most)});
    }
    if(e.name==='bits'||e.name==='sbits'){spend(sum(one,take(xs[0],e.line)));const l=length(xs[0]);return Z(l&&!l.x.size?sum(l.e,one):null,zero,null)}
    if(e.name==='parse_int'){spend(sum(one,product(xs[0].count,xs[0].count)));return Z(null,null,{e:product(con(4),sum(xs[0].count,one)),x:new Map()})}
    if(e.name==='read_byte'){spend(one);return Z(con(255),zero,null)}
    if(e.name==='write_int'){const w=take(xs[0],e.line);spend(sum(one,product(w,w)));return xs[0]}
    stop(e.line,'The time that '+e.name+' takes has no formula here.');
   }
  }
  stop(e.line??fn.line,'This form has no time formula yet.');
 }
 // A call of an earlier function is followed with the sizes that these arguments have.
 function used(g,e,xs,env){
  const at=new Map(g.params.map((p,i)=>[p.name,xs[i].count?xs[i]:{...range(p,xs[i]),cell:null,lin:undefined}]));
  const rising=new Set(g.params.filter((p,i)=>!quiet&&!xs[i].count&&e.args[i].k==='name'&&climbs(e.args[i].name)).map(p=>p.name));
  let r;try{r=follow(g,find,decl,{env:at,quiet,rising},looked,gaps,views)}
  catch(x){
   // Where signs play no part, look at the magnitudes.
   const h=x instanceof Unknown&&Known.even(g,find);
   if(h)try{r=follow(h,find,decl,{env:new Map([...at].map(([n,v])=>[n,Z(peak(v.hi,v.lo),zero,v.bits,{cell:null})])),quiet},looked,gaps,views)}catch(y){if(!(y instanceof Unknown))throw y}
  if(!r){if(x instanceof Unknown&&!x.about){x.about=g.name;x.at=e.line}throw x}}
  for(const x of r.sifts||[])together(e.args[g.params.findIndex(p=>p.name===x.k)].name,x);
  if(!quiet){cost=sum(cost,one,r.time);temporary=sum(temporary,r.space,...xs.map(x=>x.count?one:take(x,e.line)));report.push(...r.report.map(x=>({...x,fn:x.fn||g.name,depth:x.depth+around.length})))}
  // What the function has put into an array of this one.
  for(const i of e.changes||[])if(!g.params[i].keeps){const n=e.args[i].name,x=env.get(n),v=r.left.get(g.params[i].name)||nothing(),w=x.of?range(x.of,v):v;env.set(n,{...x,holds:unite(x.holds,w),added:unite(x.added,w)})}
  return r.result;
 }
 // Any element, as far as the type of the array says.
 const anything=x=>{const h=x.of?range(x.of,nothing()):nothing();return {...x,holds:h,added:h}};
 /* Is this a counter that takes a new value in every trip of a loop around here? The answer
    is that loop, or -1 for a loop around the call of this function. */
 function climbs(n){
  for(let i=around.length;i--;){if(looks[0].pace.get(around[i].s)?.climbs.includes(n))return {at:i};if(writes(around[i].s.body).has(n)||around[i].s.name===n)return null}
  if(!given?.rising?.has(n))return null;if(!fixed_)fixed_=writes(fn.body);return fixed_.has(n)?null:{at:-1};
 }
 // All trips of a loop that looks for the first divisor of n, for all n together.
 function together(n,x){
  const {at}=climbs(n),many=around.slice(at+1).reduce((y,a)=>product(y,a.T),one);
  if(at<0)sifts.push({...x,k:n,own:product(many,x.own)});else around[at].pool=sum(around[at].pool,product(many,x.own));
 }
 function first_(s,T,env){
  const f=T&&!quiet&&Known.sift(s),c=f&&climbs(f.k);if(!c)return null;
  const M=read(env,f.k).hi,i=env.get(f.i)?.is,k=f.starts.find(x=>x.a===i),half=M&&power(M,.5);if(!k||!half||!M.size)return null;
  const primes=thin(M);let few=T;for(let j=0;j<k.twos;j++)few=product(few,logarithm(M));
  return {k:f.k,at:c.at,M,own:sum(product(con(k.share),primes,T),product(con(12n),primes,half),product(con(2n),few))};
 }
 function again(e,xs,env){
  arrivals.push({e,xs});
  if(!quiet||counting)calls=sum(calls,one);
  if(!quiet){cost=sum(cost,one);temporary=sum(temporary,...xs.map(x=>x.count?one:take(x,e.line)))}
  for(const i of e.changes||[])if(!fn.params[i].keeps){const n=e.args[i].name,x=env.get(n),G=self?.holds?.get(i);if(!G){env.set(n,anything(x));continue}const h=Z(G.hi,G.lo,G.bits),w=x.of?range(x.of,h):h;env.set(n,{...x,holds:unite(x.holds,w),added:unite(x.added,w)})}
  const v=self?.result;return fn.fields?fn.fields.map(()=>nothing()):v?self.mark?{...v,lin:{calls:new Map([[e,1]]),rest:zero}}:v:nothing();
 }
 // What a test says about the variables in it.
 function when(e,env,yes){
  if(e.k==='logic'){if((e.op==='and')===yes)return when(e.b,when(e.a,env,yes),yes);return env}
  if(e.k!=='binary'||!inverse[e.op])return env;
  const op=yes?e.op:inverse[e.op],out=new Map(env);quiet++;let a,b;try{a=value(e.a,env);b=value(e.b,env)}finally{quiet--}
  // x <= hi and -x <= lo, where one of them can be missing.
  const tell=(x,hi,lo)=>{
   if(x.k==='name'){if(!out.has(x.name)||out.get(x.name).count)return;const o=out.get(x.name);out.set(x.name,{...o,hi:lower(o.hi,hi),lo:lower(o.lo,lo)});return}
   if(x.k!=='binary')return;
   quiet++;let l,r;try{l=value(x.a,env);r=value(x.b,env)}finally{quiet--}
   if(x.op==='+'){tell(x.a,plus(hi,r.lo),plus(lo,r.hi));tell(x.b,plus(hi,l.lo),plus(lo,l.hi))}
   if(x.op==='-'){tell(x.a,plus(hi,r.hi),plus(lo,r.lo));tell(x.b,plus(lo,l.hi),plus(hi,l.lo))}
   // x * x <= c, so x is at most sqrt(c) away from 0.
   if(x.op==='*'&&x.a.k==='name'&&x.b.k==='name'&&x.a.name===x.b.name){const r=hi&&power(hi,.5);if(r)tell(x.a,r,r)}
   if(x.op==='*')for(const [k,y] of [[l,x.b],[r,x.a]])if(k.is>0n)tell(y,hi&&divided(hi,k.is),lo&&divided(lo,k.is));
  };
  if(op==='<'||op==='<='||op==='=='){tell(e.a,b.hi,op==='=='?b.lo:null);tell(e.b,op==='=='?a.hi:null,a.lo)}
  if(op==='>'||op==='>='){tell(e.a,null,b.lo);tell(e.b,a.hi,null)}
  return out;
 }
 const share=(a,b)=>a===b?a:a.count?{...a,holds:unite(a.holds,b.holds),added:unite(a.added,b.added)}:{...unite(a,b),cell:a.cell,decl:a.decl};
 function join(a,b){if(!a||!b)return a||b;const out=new Map();for(const [n,x] of a)if(b.has(n))out.set(n,share(x,b.get(n)));return out}
 const only=(env,keep)=>env&&new Map([...env].filter(([n])=>keep.has(n)));
 const grown=(cell,v,line)=>{if(!quiet&&cell)cell.size=most(cell.size,take(v,line))};
 function loop(s,env){
  const written=[...writes(s.body)].filter(n=>env.has(n)),numbers=written.filter(n=>!env.get(n).count),lists=written.filter(n=>env.get(n).count),keep=new Set(env.keys());
  const facts=looks[0].pace.get(s)?.facts||[],each=s.k==='for'?{...s.from?env.get(s.from).holds:exact(s.start+BigInt(Math.max(0,s.count-1))),is:undefined}:null;
  if(s.k==='for'&&!s.from){const last=s.start+BigInt(Math.max(0,s.count-1));Object.assign(each,Z(con(last>0n?last:0n),con(s.start<0n?-s.start:0n),null))}
  // x <= r wherever a trip starts, for a number r that this loop leaves alone.
  const tops=looks[0].pace.get(s)?.falls.filter(f=>f.x)||[];
  const begin=head=>{
   let e=new Map(head);if(each)e.set(s.name,{...each,cell:null});if(s.k!=='while')return e;e=when(s.e,e,true);
   for(const f of tops){const x=e.get(f.x),r=highest({c:f.m.c-f.e,t:f.m.t},e);if(x&&!x.count&&r)e.set(f.x,{...x,hi:lower(x.hi,r)})}
   return e;
  };
  // Any state in which a trip can start.
  let head=new Map(env);
  for(const n of numbers){const x=env.get(n);head.set(n,{...range(x.decl,nothing()),cell:x.cell,decl:x.decl})}
  for(const n of lists){const x=env.get(n);head.set(n,{...x,holds:x.of?range(x.of,nothing()):nothing()})}
  // A number that falls again and again does not get far from where it began on the way.
  const fall=s.k==='while'&&falling(s),from=fall&&numbers.includes(fall.x)?env.get(fall.x):null,far_=from&&from.hi&&from.lo&&(fall.wild||fall.floor||fall.plus&&!fall.all||positive(from))?sum(product(most(from.hi,from.lo),con(fall.rise)),con(fall.high)):null;
  let near=new Map();
  const learn=()=>{
   for(const {name,m} of looks[0].pace.get(s)?.whole||[]){const o=head.get(name),h=o?.holds&&highest(m,head);if(h)head.set(name,{...o,holds:{...o.holds,hi:lower(o.holds.hi,h),lo:lower(o.holds.lo,zero)}})}
   for(const [x,t] of near){const o=head.get(x);head.set(x,{...o,hi:lower(o.hi,t),lo:lower(o.lo,t)})}
   if(far_){const x=head.get(fall.x);head.set(fall.x,{...x,hi:lower(x.hi,far_),lo:lower(x.lo,far_)})}
   for(let i=0;i<3;i++)for(const f of facts)for(const [text,a] of f.t)if(numbers.includes(text)){
    const h=highest(f,head,text);if(!h)continue;
    const x=head.get(text),k=a<0n?-a:a,v=divided(h,k);
    // a*x + rest >= 0: with a < 0, x <= rest/|a|. With a > 0, -x <= rest/a.
    const next=a<0n?{...x,hi:lower(x.hi,v)}:{...x,lo:lower(x.lo,v)};head.set(text,next);
   }
  };
  learn();
  /* The search below starts from states about which little is known. What the function returns
     and hands on there says nothing: only the last state counts. */
  const inward=recursive.length&&hands_(s.body),was_=inward&&{n:arrivals.length,left:new Map(left),result};
  // Numbers that take turns: is the largest of them at the start a limit for them all, in every trip?
  const loose=numbers.filter(x=>!head.get(x).hi||!head.get(x).lo);
  if(loose.length&&loose.every(x=>env.get(x).hi&&env.get(x).lo)){
   const M=loose.flatMap(x=>[env.get(x).hi,env.get(x).lo]).reduce(most),try_=new Map(head),fits=(v,h)=>v&&key2(most(h,v))===key2(h);
   for(const x of loose){const h=head.get(x);try_.set(x,{...h,hi:h.hi||M,lo:h.lo||M})}
   quiet++;let after;try{after=only(block(s.body,begin(try_)).env,keep)}finally{quiet--}
   if(!after||loose.every(x=>{const h=head.get(x),a=after.get(x);return (h.hi||fits(a.hi,M))&&(h.lo||fits(a.lo,M))})){head=try_;learn()}
  }
  let n=trips(s,env,null);
  if(n?.ahead){const p=ending_(s),v=read(env,p.x),m=peak(v.hi,v.lo);for(const x of numbers)if(p.tops.has(x)){const [k,c]=p.tops.get(x);near.set(x,sum(product(con(k),m),con(c)))}learn()}
  for(let round=0;round<6;round++){
   const tag='#'+tagged++,marked=new Map(head);
   for(const x of numbers){const v=head.get(x);marked.set(x,{...v,is:undefined,of:undefined,far:new Map(v.far||[]).set(tag+x,start()),bits:length(v)||{e:zero,x:new Map([[tag,1]])}})}
   for(const x of lists){const v=head.get(x),h=v.holds;marked.set(x,{...v,added:undefined,holds:{...h,far:undefined,bits:length(h)||{e:zero,x:new Map([[tag,1]])}}})}
   quiet++;let after;try{after=only(block(s.body,begin(marked)).env,keep)}finally{quiet--}
   if(!after)break;
   n=trips(s,env,head)||n;
   const next=new Map(head);let changed=false;
   const better=(x,o)=>{   // o was unknown and now is known, or is lower
    if(!x||x===o)return o;if(o&&lower(x,o)===o)return o;if(o&&key2(x)===key2(o))return o;changed=true;return x};
   for(const x of numbers){
    const h=head.get(x),a=after.get(x),z=env.get(x),[u,c,d,b]=a.far?.get(tag+x)||[];
    let hi=peak(z.hi,a.hi),lo=peak(z.lo,a.lo);
    const over=u&&(u.size?n&&product(n.n,u):zero),under=d&&(d.size?n&&product(n.n,d):zero);   // all trips together
    if(over&&z.hi)hi=lower(hi,sum(most(z.hi,c),over));
    if(under&&z.lo)lo=lower(lo,sum(most(z.lo,b),under));
    // Trips of the loops around this one see the same movement.
    const far=new Map();for(const [k,[p,q,r,w]] of z.far||[]){const e=[...over&&p?[sum(p,over),sum(most(q,c),over)]:[null,null],...under&&r?[sum(r,under),sum(most(w,b),under)]:[null,null]];if(e[0]||e[2])far.set(k,e)}
    next.set(x,{...h,hi:better(hi,h.hi),lo:better(lo,h.lo),far});
   }
   for(const x of lists){const h=head.get(x),a=after.get(x),z=env.get(x);
    // An element was there before the loop, or some trip has put it there.
    const w=a.added,hi=w?peak(z.holds.hi,w.hi):z.holds.hi,lo=w?peak(z.holds.lo,w.lo):z.holds.lo;next.set(x,{...h,added:unite(z.added,w),holds:{...h.holds,hi:better(hi,h.holds.hi),lo:better(lo,h.holds.lo),far:undefined}})}
   // What has no formula may still have few digits: the longest of them gets a little longer each trip.
   const open=[...numbers.map(x=>[next.get(x),after.get(x),env.get(x),v=>next.set(x,{...next.get(x),bits:v})]),...lists.map(x=>[next.get(x).holds,after.get(x).holds,env.get(x).holds,v=>next.set(x,{...next.get(x),holds:{...next.get(x).holds,bits:v}})])].filter(([h])=>!(h.hi&&h.lo));
   if(open.length&&n&&open.every(([h])=>!h.bits)){
    let gain=zero,base={e:zero,x:new Map()},ok=true;
    for(const [,a,z] of open){
     const l=a.bits||length(a),b=flat(length(z));if(!l||!b){ok=false;break}
     const k=l.x.get(tag)||0;if(k>1||k===1&&l.x.size>1){ok=false;break}
     // Without the old numbers, it is a new start. Otherwise it is this much longer.
     if(k){gain=most(gain,l.e);if(l.alt)base=both_(base,{e:l.alt,x:new Map()})}else base=both_(base,flat(l));
     base=both_(base,b);
    }
    if(ok){const bits={e:sum(base.e,product(n.n,gain)),x:base.x};for(const o of open)o[3](bits);changed=true}
   }
   head=next;learn();
   if(!changed)break;
  }
  n=trips(s,env,head);
  if(!quiet&&!n)stop(s.self||s.line,s.k==='while'||s.k==='forever'?'No limit was found for the number of trips of this loop.':'No limit was found for this loop.');
  // Some facts hold only once there is a first trip. Then the state without a trip counts too.
  const may=looks[0].pace.get(s)?.entered&&s.k==='while',end=()=>s.k==='while'?may?join(when(s.e,head,false),when(s.e,env,false)):when(s.e,head,false):head;
  if(inward){arrivals.length=was_.n;left.clear();for(const [k,v] of was_.left)left.set(k,v);result=was_.result;if(quiet)block(s.body,begin(head))}
  if(quiet)return only(end(),keep);
  const T=n.n,entry={s,T,env,pool:zero};
  // Never entered: then only the test counts, whatever the body says.
  if(!T.size&&(s.k==='while'||s.k==='for')&&!s.parallel){if(s.k==='while')value(s.e,env);cost=sum(cost,one);report.push({line:s.self||s.line,depth:around.length,trips:zero,shared:null,body:zero});return only(env,keep)}
  // The cost of one trip, in any state.
  const outer=cost,outerCalls=calls;cost=zero;calls=zero;
  if(s.k==='while'){value(s.e,head);if(may){const c=cost;cost=zero;value(s.e,env);cost=most(c,cost)}}const test=cost;cost=zero;
  around.push(entry);const where=report.length;
  let mem;try{mem=block(s.body,begin(head)).mem}finally{around.pop()}
  const body=sum(cost,one,test),inside=calls;cost=outer;calls=sum(outerCalls,product(T,inside));
  // All trips of this loop during all trips of a loop around it, paid from one quantity.
  const wrap=from=>around.slice(0,from).reduce((x,a)=>product(x,a.T),one),options=[{t:product(wrap(around.length),T),at:-1}];
  around.forEach((a,i)=>{
   const p=looks[0].pace.get(a.s),list=p?.paid.get(s)||[];
   for(const {m,d} of list){const h=highest(m,a.env);if(h)options.push({t:product(wrap(i),sum(h,product(a.T,con(d)))),at:i,own:sum(h,product(a.T,con(d)))})}
   // The same if x starts at i and at least doubles until it passes m.
   if(i===around.length-1&&p)for(const f of looks[0].pace.get(s)?.falls||[])if(f.kind==='grow'&&!f.by&&!f.e&&p.rises.includes(begun(a.s,s,f.x))){const g=highest(f.m,env);if(g){const t=product(con(3n),g);options.push({t:product(wrap(i),t),at:i,own:t})}}
   // Steps of 1, 2, 3 and so on: m/1 + m/2 + m/3 + ... is at most m * log.
   if(i===around.length-1&&p)for(const f of [...looks[0].pace.get(s)?.falls||[],...lately.get(s)||[]])if(f.by&&p.rises.includes(f.by)){
    // The digits of m/1, m/2, m/3 and so on, down to 1: log2(m/i) + 1 for i <= m, and the logs add up to m * log2(e) at most.
    // The digits of m/1, m/2, m/3 and so on add up to 3m at most: log2(m/i) + 1 for i <= m.
    if(f.kind==='grow'){const g=highest(f.m,env);if(g){const t=product(con(3n),g);options.push({t:product(wrap(i),t),at:i,own:t})}continue}
    // The digits of the digits of m/i, and 2: not more than the digits of m/i, and 2.
    if(f.kind==='square'){const g=highest(f.m,env);if(g){const t=sum(product(con(3n),g),product(con(2n),a.T));options.push({t:product(wrap(i),t),at:i,own:t})}continue}
    // m/1 + m/4 + m/9 + ... is below 2m.
    if(f.square){const g=highest(f.m,env);if(g){const t=sum(product(con(2n),g),a.T);options.push({t:product(wrap(i),t),at:i,own:t})}}
    const g=highest(f.m,env),h=g&&f.k?divided(f.plus===undefined?g:most(g,zero),f.k):g;if(h){const t=sum(product(h,logarithm(a.T)),product(a.T,con(1n+(f.plus||0n))));options.push({t:product(wrap(i),t),at:i,own:t})}
   }
  });
  const pick=options.reduce((x,y)=>lower(x.t,y.t)===x.t?x:y),few=first_(s,T,env);
  cost=sum(cost,one,test,entry.pool);
  if(few&&!covers(few.at<0?product(T,few.M):pick.at===few.at?pick.own:product(T,around[few.at].T),few.own).length){together(few.k,{own:product(few.own,body)});pick.at=-1}
  else if(pick.at<0)cost=sum(cost,product(T,body));else around[pick.at].pool=sum(around[pick.at].pool,product(pick.own,body));
  report.splice(where,0,{line:s.self||s.line,depth:around.length,trips:pick.at<0?T:pick.own,shared:pick.at<0?null:around[pick.at].s.line,...few&&pick.at===-1?{few:few.k}:{},body});
  const out=end();
  hold(mem);
  return only(out,keep);
 }
 const key2=x=>[...x].map(([k,t])=>k+':'+t.c).sort().join();
 let held=zero;const hold=x=>{held=most(held,x)};
 // Returns the state at the end, or null if no run gets there, and the memory it needs.
 function block(stmts,start){
  let env=new Map(start);const cells=[],keep=new Set(start.keys()),before=held;held=zero;
  const declare=(s,v)=>{const cell={size:quiet?zero:v.count?product(v.count,most(take(v.holds,s.line),one)):take(v,s.line),count:v.count};cells.push(cell);env.set(s.name,{...v,cell,decl:s.k==='var'?{...s,type:'int'}:null})};
  for(const s of stmts){
   if(!env)break;
   const last=temporary;temporary=zero;
   switch(s.k){
    case 'let':case 'var':{const v=range({...s,type:'int'},value(s.e,env));if(!quiet)spend(take(v,s.line));declare(s,v);break}
    case 'set':{const x=env.get(s.name),v=range(x.decl,value(s.e,env));if(!quiet)spend(take(v,s.line));grown(x.cell,v,s.line);env.set(s.name,{...v,cell:x.cell,decl:x.decl});break}
    case 'unpack':{const v=value(s.e,env);spend(one);s.names.forEach((n,i)=>{const x=Array.isArray(v)?v[i]:nothing();if(!quiet)spend(take(x,s.line));declare({name:n,line:s.line},x)});break}
    case 'array':{const v=value(s.e,env),c=con(s.exact);if(!quiet)spend(s.blank?one:sum(one,product(c,take(v,s.line))));declare(s,{count:c,holds:v,...s.cells?.domain?{of:{...s,k:'var',type:'int',domain:s.cells.domain,cells:undefined}}:{}});break}
    case 'put':{
     const v=value(s.e,env);value(s.index,env);const x=env.get(s.name);if(!quiet){const w=take(v,s.line);spend(w);if(x.cell&&!(x.cell.given&&key2(w)===key2(one)))x.cell.size=most(x.cell.size,product(x.count,w))}
     const w=x.of?range(x.of,v):v;env.set(s.name,{...x,holds:unite(x.holds,w),added:unite(x.added,w)});break;
    }
    case 'print':{if(s.e){const v=value(s.e,env);const w=quiet?zero:take(v,s.line);spend(product(w,w))}spend(one);break}
    // That a list has room says little: a limit from the inputs is worth more than one from its size.
    case 'assert':value(s.e,env);spend(one);if(s.code!=='Capacity')env=when(s.e,env,true);break;
    case 'recur':case 'return':{
     const v=value(s.e,env);spend(one);
     for(const p of fn.params)if(p.changed&&!p.keeps){const h=env.get(p.name).holds;left.set(p.name,left.has(p.name)?unite(left.get(p.name),h):h)}
     if(!(s.k==='recur'||own(s.e))||fn.fields)returned(v,s);
     env=null;break;
    }
    case 'if':{
     value(s.e,env);spend(one);
     const c0=cost,k0=calls,a=block(s.yes,when(s.e,env,true)),c1=cost,k1=calls;cost=c0;calls=k0;
     const b=block(s.no,when(s.e,env,false)),rare=quiet?null:seldom(s,env,k1.size?null:c0,c1);if(rare)cost=sum(cost,rare);else cost=most(c1,cost);calls=most(k1,calls);hold(most(a.mem,b.mem));env=join(a.env,b.env);break;
    }
    case 'match':{
     const v=value(s.e,env);spend(one);let out=null,c0=cost,k0=calls,c=cost,k=calls;
     for(const a of s.arms){cost=c0;calls=k0;const inner=new Map(env);if(a.tag==='Ok')inner.set(a.name,{...v,cell:null});const r=block(a.body,inner);out=join(out,r.env);hold(r.mem);c=most(c,cost);k=most(k,calls)}
     cost=c;calls=k;env=out;break;
    }
    case 'while':case 'for':case 'forever':if(s.parallel)stop(s.line,'Parallel loops have no time formula yet.');env=loop(s,env);break;
    default:stop(s.line,'This form has no time formula yet.');
   }
   hold(temporary);temporary=last;
  }
  const mem=quiet?zero:sum(held,...cells.map(c=>c.size));held=before;
  return {env:only(env,keep),mem};
 }
 /* if i % m == c, where i goes up by 1 in every trip: in T trips this is true at most
    T / m + 1 times. So the cost of the branch counts once, and divided by m in every trip. */
 function seldom(s,env,c0,c1){
  const a=around.at(-1),e=s.e;if(!c0||!a||e.k!=='binary'||e.op!=='=='||e.a.k!=='binary'||e.a.op!=='%'||e.a.a.k!=='name'||e.a.b.k!=='name'||e.b.k!=='num')return null;
  const i=e.a.a.name,m=e.a.b.name,of=env.get(m)?.of,body=a.s.body,end=body.at(-1),w=writes(body);if(!of||w.has(m)||fn.params.every(p=>p.name!==of))return null;
  if(a.s.k==='for'?a.s.name!==i||a.s.from:!(end?.k==='set'&&end.name===i&&end.e.k==='binary'&&end.e.op==='+'&&end.e.a.k==='name'&&end.e.a.name===i&&end.e.b.k==='num'&&end.e.b.v===1n&&!writes(body.slice(0,-1)).has(i)))return null;
  const branch=formula([...c1].map(([k,t])=>[t.c-(c0.get(k)?.c||0n),t.m]));if(![...branch.values()].some(t=>(t.m.get(of)?.[0]||0)>=1))return null;
  a.pool=sum(a.pool,branch);return formula([...branch.values()].map(t=>[t.c,(t.m.get(of)?.[0]||0)>=1?joined(t.m,new Map([[of,[-1,0,0]]])):t.m]));
 }
 let result=null;const left=new Map();
 let watch=null;
 function returned(v,s){
  if(watch)watch(v,s);
  if(fn.fields){const list=Array.isArray(v)?v:fn.fields.map(()=>nothing());result=fn.fields.map((f,i)=>result?unite(result[i],range(f,list[i])):range(f,list[i]))}
  else{const r=range(fn,v);result=result?unite(result,r):r}
 }
 const params=()=>given?given.env:new Map(fn.params.map(p=>{
  const d=decl(p);
  if(d.t!=='int')return [p.name,{count:d.exact?con(d.exact):size('len('+p.name+')'),holds:d.t.startsWith('text')?Z(con(255),zero,null):Z(size('largest('+p.name+')'),d.cells&&d.cells[0]>=0n?zero:size('largest('+p.name+')'),null),...p.changed?{cell:{size:zero,given:true}}:{},...p.cells?{of:{k:'var',type:'int',name:p.name,domain:p.cells.domain}}:{}}];
  return [p.name,Z(d.hi!==null&&d.hi<=0n?zero:size(p.name),d.lo!==null&&d.lo>=0n?zero:size(p.name),null,{cell:null,of:p.name})];
 }));
 // An array from outside takes no memory of this run, but longer numbers in it do.
 const growth=()=>given?[]:fn.params.filter(p=>p.changed).map(p=>entry.get(p.name).cell.size);
const hands=new Map(),hands_=b=>{if(!hands.has(b)){let yes=false;every(b,e=>{if(own(e))yes=true});hands.set(b,yes)}return hands.get(b)};
 const recursive=[];every(fn.body,e=>{if(own(e))recursive.push(e)});
 const entry=params();
 if(!recursive.length){
  const r=block(fn.body,entry);
  return {time:cost,space:sum(r.mem,...growth()),result:signed(result||nothing()),report,sifts,left};
 }
 return recursion();

 /* Calls of the function to itself. Each lowers a quantity, so there are only so many
    levels, and a run makes at most k calls of its own. */
 function recursion(){
  const site=looks[0].r.sites||[],line=recursive[0].line;
  if(!looks[0].r.first||!site.length||recursive.some(e=>!site.some(s=>s.e===e)))stop(line,'No limit was found for how deep these calls go.');
  const falls=looks[0].r.depth();
  const levels=best(falls.map(f=>{const n=count(f,entry);return n&&{n,by:f}}).filter(Boolean));
  if(!levels)stop(line,'No limit was found for how deep these calls go.');
  // The parameters at any depth, found as for a loop.
  let head=new Map(entry);
  for(const p of fn.params)if(!entry.get(p.name).count)head.set(p.name,range(p,nothing()));
  self={result:null};
  const D=levels.n,ints=fn.params.filter(p=>!entry.get(p.name).count).map(p=>p.name);
  // A size that no call raises stays what it was.
  const still=looks[0].r.steady();
  for(const n of ints)if(still.has(n)){const xs=[...still.get(n)].map(k=>entry.get(k)),m=xs.map(x=>peak(x.hi,x.lo)).reduce(most);head.set(n,{...head.get(n),hi:lower(head.get(n).hi,m),lo:head.get(n).lo&&!head.get(n).lo.size?zero:m})}
  const attempt=()=>{quiet++;arrivals.length=0;result=null;try{block(fn.body,head);return arrivals.slice()}finally{quiet--}};
  /* What can the elements of the arrays be, at any depth? Suppose that no array that goes into
     a call or comes out of one holds more than G. If the function keeps to that whenever its
     own calls do, it always holds. G starts as what the arrays hold at first. */
  const arrays=fn.params.map((p,i)=>({p,i})).filter(({p})=>entry.get(p.name).count);
  const inside=(v,G)=>!v||['hi','lo'].every(k=>!G[k]||v[k]&&key2(most(G[k],v[k]))===key2(G[k]));
  const elements=()=>{
   if(!arrays.length)return;
   // A call can also pass on a longer list than the one that came in. Then only the room is known.
   for(const {i} of arrays){const seen=attempt();for(const {p,i} of arrays){const x=head.get(p.name);if(!seen.every(s=>s.xs[i].count&&key2(most(x.count,s.xs[i].count))===key2(x.count)))head.set(p.name,{...x,count:con(decl(p).exact??decl(p).cap),grown:true})}}
   // Each array has a limit of its own. One without a limit holds anything.
   const put=(x,G)=>{const h=G?Z(G.hi,G.lo,G.bits):nothing();return {...x,holds:x.of?range(x.of,h):h}};
   const say=()=>{self.holds=G;for(const {p,i} of arrays)head.set(p.name,put(head.get(p.name),G.get(i)))};
   const G=new Map(arrays.map(({p,i})=>[i,entry.get(p.name).holds])),comes=seen=>({p,i})=>[...seen.map(s=>s.xs[i].holds),...p.changed&&!p.keeps?[left.get(p.name)]:[]].filter(Boolean);
   for(let round=0;round<9;round++){
    say();left.clear();
    const out=arrays.map(comes(attempt())),wide=arrays.filter(({i},j)=>G.get(i)&&!out[j].every(v=>inside(v,G.get(i))));
    if(!wide.length)break;
    for(const {i} of wide)G.set(i,round<4?out[arrays.findIndex(a=>a.i===i)].reduce(unite,G.get(i)):null);
    if(round===8)for(const i of G.keys())G.set(i,null);
   }
   /* What a function that changes a list returns goes through $result, an array of one element that
      each run fills for the one that called it. So it grows once at each level, as a result does. */
   const last=arrays.find(({p,i})=>p.hide&&p.name==='$result'&&!G.get(i));
   if(last){
    const tag='#'+tagged++;G.set(last.i,Z(null,null,{e:zero,x:new Map([[tag,1]])}));say();left.clear();attempt();
    const l=flat(left.get(last.p.name)?.bits),k=l?.x.get(tag)||0;
    G.set(last.i,l&&k<=1&&[...l.x.keys()].every(x=>x===tag)?Z(null,null,{e:sum(most(flat(length(entry.get(last.p.name).holds))?.e||one,l.e),product(sum(D,one),l.e)),x:new Map()}):null);
   }
   say();left.clear();
  };
  elements();
  for(let round=0;round<5;round++){
   const tag='#'+tagged++,plain=head;head=new Map(head);
   for(const n of ints){const v=head.get(n);head.set(n,{...v,far:new Map([[tag+n,start()]]),bits:length(v)||{e:zero,x:new Map([[tag,1]])}})}
   const seen=attempt();head=plain;let changed=false;
   const next=new Map(head);let gain=zero,base={e:zero,x:new Map()},ok=true;const open=[];
   fn.params.forEach((p,i)=>{
    if(!ints.includes(p.name))return;
    const h=head.get(p.name),z=entry.get(p.name),a=seen.map(s=>range(p,s.xs[i])).reduce(unite),[u,c,d,b]=a.far?.get(tag+p.name)||[];
    let hi=peak(z.hi,a.hi),lo=peak(z.lo,a.lo);if(u&&z.hi)hi=lower(hi,sum(most(z.hi,c),product(D,u)));if(d&&z.lo)lo=lower(lo,sum(most(z.lo,b),product(D,d)));
    if(hi&&!h.hi||lo&&!h.lo)changed=true;
    next.set(p.name,{...h,hi:h.hi||hi,lo:h.lo||lo});
    if(!(next.get(p.name).hi&&next.get(p.name).lo)){open.push(p.name);const l=flat(a.bits||length(a));if(!l||(l.x.get(tag)||0)>1)ok=false;else{if(l.x.get(tag))gain=most(gain,l.e);else base=both_(base,l);base=both_(base,flat(length(z)))}}
   });
   if(!changed&&open.length&&ok&&open.every(n=>!head.get(n).bits)){for(const n of open)next.set(n,{...next.get(n),bits:{e:sum(base.e,product(D,gain)),x:new Map()}});changed=true}
   head=next;if(!changed)break;
  }
  // With the limits of the numbers, more may be known about the elements.
  if(self.holds===null)elements();
  const parts=shares();
  // The result, if it is a sum of what the calls return and of a rest: at most the sum of all the rests.
  if(!fn.fields)for(const s of parts){
   if(self.known||s.how.circled)break;
   const seen=look(s,()=>{
    quiet++;counting=true;self.mark=true;self.result=range(fn,Z(null,zero,null));calls=zero;
    try{block(fn.body,s.env);return {v:result,k:constant(calls)}}finally{quiet--;counting=false;self.mark=false}
   });
   if(!seen?.v||seen.k===null)continue;
   const l=linear(seen.v),low=seen.v.lo&&!seen.v.lo.size,c=l&&Math.max(1,...l.calls.values()),k=low&&c&&c<=64?seen.k*BigInt(Math.ceil(c)):0n,N=k&&many(k),hi=N&&whole(c>1?{...s,how:{part:s.how.part}}:s,l.rest,N,k);
   if(hi)self.known=Z(hi,zero,null);
  }
  // Or what the calls return, and a little more at each level.
  if(!self.known)for(let round=0;round<3;round++){
   const tag='#'+tagged++;self.result=result_(tag);attempt();
   if(!result||Array.isArray(result))break;
   const [u,c,d,b0]=result.far?.get(tag)||[];
   const free=ends(head);
   let hi=result.hi,lo=result.lo,bits=null;
   if(!hi&&u&&free?.hi)hi=sum(most(free.hi,c),product(sum(D,one),u));if(!lo&&d&&free?.lo)lo=sum(most(free.lo,b0),product(sum(D,one),d));
   const l=flat(result.bits),k=l?.x.get(tag)||0,b=flat(free&&length(free));if(!(hi&&lo)&&l&&b&&k<=1&&[...l.x.keys()].every(x=>x===tag))bits={e:sum(most(b.e,l.e),product(sum(D,one),l.e)),x:new Map()};
   const now=Z(hi,lo,bits),old=self.known;self.known=now;
   if(old&&!!old.hi===!!hi&&!!old.lo===!!lo&&!!old.bits===!!bits)break;
  }
  self.result=self.known?range(fn,self.known):range(fn,nothing());
  arrivals.length=0;result=null;cost=zero;calls=zero;temporary=zero;report.length=0;
  const r=block(fn.body,head),k=constant(calls)??worst(calls,reaches(fn,decl));   // with ranges, as many as the largest input makes
  const marking=falls.find(f=>f.once&&f.from!==null);if(marking){const kept_={cost,calls,temporary,result,report:report.slice()},x=marked_(marking,r);if(x)return x;({cost,calls,temporary,result}=kept_);report.length=0;report.push(...kept_.report)}
  if(k===null)stop(line,'Each call makes more calls the larger its input is. That has no formula yet.');
  const N=many(k);
  if(!N&&!parts.length)stop(line,'These calls branch in a way that has no formula yet.');
  let time=N&&product(N,sum(cost,one)),runs=N;const mem=r.mem,ended=result;
  let steps=report.slice();
  for(const s of parts){
   const each=look(s,()=>{block(fn.body,s.env);return {cost:sum(cost,one),report:report.slice()}}),x=each&&whole(s,each.cost,N,k);
   if(x&&(!time||lower(time,x)===x)){time=x;steps=each.report}
  }
  if(!time)stop(line,'These calls branch in a way that has no formula yet.');
  report.length=0;report.push(...steps);result=ended;
  report.unshift({line,depth:0,trips:N||time,calls:true,branch:k,levels:sum(D,one)});
  const exact=!given&&!fn.fields&&counted_();
  const final=Array.isArray(result)?result:self.known&&!(result?.hi&&result?.lo)?unite(result||nothing(),self.known):result;
  return {time,left,space:sum(product(sum(D,one),sum(mem,one)),...growth()),result:final&&!Array.isArray(final)?signed({...final,lin:undefined}):final||nothing(),report,...exact?{exact}:{}};
  /* Every run either marks an element that had no mark, and no run takes a mark away, or it
     ends in the first few statements. So at most as many runs as there are elements go on,
     and each other run was called by one of those (few_runs in Marks.lean). */
  function marked_(by,r){
   const m=con(by.m.c),full=sum(cost,one),each=calls,all=report.slice(),own=result,mem=r.mem;
   let time=product(m,full);
   if(by.from){
    report.length=0;cost=zero;calls=zero;temporary=zero;result=null;block(fn.body.slice(0,by.from),head);if(calls.size)return null;
    const short=sum(one,product(m,each));time=sum(time,product(short,sum(cost,one)));
   }
   report.length=0;report.push(...all);result=own;
   report.unshift({line,depth:0,trips:m,calls:true,branch:constant(each)??each,levels:sum(D,one)});
   const final=Array.isArray(own)?own:self.known&&!(own?.hi&&own?.lo)?unite(own||nothing(),self.known):own;
   return {time,left,space:sum(product(sum(D,one),sum(mem,one)),...growth()),result:final&&!Array.isArray(final)?signed({...final,lin:undefined}):final||nothing(),report};
  }
  /* The number of runs has a name of its own. What is left is what a run costs. If x is at most
     the sum of what the calls return and r, then the result of a run is at most r times the
     runs below it. Few runs have so many below them that this takes a second word: at each
     level, fewer than one in 2^64. So on average such a number has less than 3 words, and a
     product of two of them less than 9. */
  function counted_(){
   const ws=Known.ways(fn);if(!ws)return null;
   const kept_={cost,calls,temporary,result,known:self.result,arrivals:arrivals.slice(),report:report.slice()};
   try{
    let r=self.known;if(!(r?.hi&&r?.lo&&constant(r.hi)!==null&&constant(r.lo)!==null)){
     const s=Known.spread(fn),parts=s&&[...s.names].map(([n,c])=>{const x=head.get(n),m=peak(x.hi,x.lo);return m&&product(m,con(c))}),far=total(D)>1n<<20n||[...D.values()].some(t=>[...t.m.values()].reduce((s,[a,b,e])=>s+a+b+e*1e9,0)>2);
     // At most 2^20 levels times two sizes.
     if(far)return null;
     if(s&&parts.every(Boolean)){const x=product(sum(con(s.c),...parts),size(RESULTS));r=Z(x,x,null)}else{
     quiet++;self.mark=true;self.result=range(fn,Z(null,zero,null));result=null;let v;try{block(fn.body,head);v=result}finally{quiet--;self.mark=false}
     const l=v&&linear(v);if(!l||!v.lo||v.lo.size||[...l.calls.values()].some(c=>c>1)||[...l.rest.values()].some(t=>[...t.m.values()].some(p=>p[2])))return null;
     r=Z(product(most(l.rest,one),size(RESULTS)),zero,null);
    }}
    self.result=range(fn,r);result=null;cost=zero;calls=zero;temporary=zero;report.length=0;
    const mem=block(fn.body,head).mem,c=constant(cost),each=constant(mem);if(c===null)return null;
    const k=Known.closed(fn),name=k?k.name:'runs('+fn.params.map(p=>p.name).join(', ')+')';
    return {name,runs:'runs('+fn.params.map(p=>p.name).join(', ')+')',closed:k,most:(c+1n)*(k?.twice?2n:1n),least:BigInt(Known.cheapest(fn)),...k&&each!==null&&constant(r.hi)===null?{space:room(k,each,r.hi)}:{}};
   }catch(e){if(!(e instanceof Unknown))throw e;return null}
   finally{({cost,calls,temporary,result}=kept_);self.result=kept_.known;arrivals.length=0;arrivals.push(...kept_.arrivals);report.length=0;report.push(...kept_.report)}
  }
  /* Memory: at each level a run keeps what its earlier calls returned. Such a number has at most
     as many bits as the number of runs. */
  function room(k,each,hi){
   const rest=logarithm(formula([...hi.values()].map(t=>[t.c,mono([...t.m].filter(([n])=>n!==RESULTS))]))),n=k.sizes[0],log=formula([[1n,mono([[n,[0,1,0]]])]]);
   if(k.kind==='between'&&!k.digits)return null;
   const bits=k.kind==='choose'?sum(...k.sizes.map(size),con(2),rest):sum(product(log,log),product(log,con(k.digits)),con(64),rest),levels=sum(D,one),long=sum(one,k.kind==='choose'?formula([...bits.values()].flatMap(t=>[...per(formula([[t.c,t.m]])).values()].map(u=>[u.c,u.m]))):per(bits));
   // Where the call on n - d comes first, nothing is kept on the way down to it.
   let most=product(con(each+1n),k.first?sum(levels,product(sum(log,con(2)),long)):product(levels,long));
   // m / log m grows with m, so a * b / log a is at most a^2 / log a or b^2 / log b.
   if(k.sizes.length===2){const [x,y]=k.sizes,own=n=>mono([[n,[2,-1,0]]]);most=formula([...most.values()].flatMap(t=>{const a=t.m.get(x),b=t.m.get(y);return t.m.size===2&&a?.[0]===1&&b?.[0]===1&&!a[2]&&!b[2]&&a[1]+b[1]===-1&&a[1]*b[1]===0?[[t.c,own(x)],[t.c,own(y)]]:[[t.c,t.m]]}))}
   const lead=k.kind==='choose'?formula(k.sizes.map(x=>[1n,mono([[x,[2,-1,0]]])])):k.first?size(n):product(size(n),log);
   return {most,lead,held:k.held};
  }
  // How many runs there are, if each makes k calls.
  function many(k){
   if(k<=1n)return sum(D,one);
   if(levels.by.kind==='step'){
    const x=exponential(Number(k),D),all=x&&product(x,con(2)),each=levels.by.each?.map(Number).sort((a,b)=>a-b).slice(0,Number(k));
    /* The calls get m - d1, m - d2, ... With r^-d1 + r^-d2 + ... = 1 there are at most
       2 * r^(m + d) runs, where d is the largest of them. */
    if(each?.length===Number(k)&&each.some(d=>d>1)){
     let lo=1,hi=Number(k);for(let i=0;i<200;i++){const r=(lo+hi)/2;if(each.reduce((s,d)=>s+Math.pow(r,-d),0)>1)lo=r;else hi=r}
     const m=highest(levels.by.m,entry),e=Math.log2(hi),ts=m&&[...m.values()];
     if(ts&&ts.every(t=>!t.m.size&&t.c<200n||t.m.size===1&&t.c<1000n&&(([a,b,e])=>a===1&&!b&&!e)([...t.m.values()][0]))){const c=ts.filter(t=>!t.m.size).reduce((s,t)=>s+Number(t.c),0)+each.at(-1);return formula([[BigInt(Math.ceil(2*Math.pow(hi,c)*(1+1e-9))),mono(ts.filter(t=>t.m.size).map(t=>[[...t.m.keys()][0],[0,0,Number(t.c)*e]]))]])}
    }
    return all;
   }
   const m=highest(levels.by.m,entry),b=Number(levels.by.k),x=m&&power(m,trim(Math.log2(Number(k))/Math.log2(b/(b-1))));return x&&sum(product(x,con(2n*k*k)),one);
  }
  // Quantities that the calls of one run may divide between them: x, or x - y.
  function shares(){
   const out=[],mark=n=>'\u00a7'+n,put=(x,y)=>{
    if(out.length>3||!ints.includes(x)||y&&!ints.includes(y)||out.some(o=>o.x===x&&o.y===y))return;
    const how=looks[0].r.divide(x,y);if(!how||!how.sum&&!how.part)return;
    const g=y?mark(x)+' - '+mark(y):mark(x),g0=highest({c:0n,t:y?[[x,1n],[y,-1n]]:[[x,1n]]},entry),env=new Map(head);if(!g0)return;
    if(y)for(const n of [x,y])env.set(n,{...env.get(n),of:mark(n)});else env.set(x,{...env.get(x),hi:size(g)});
    out.push({x,y,how,g,g0,env});
   };
   for(const f of falls){const up=f.m.t.filter(t=>t[1]===1n),down=f.m.t.filter(t=>t[1]===-1n);if(f.m.t.length===1&&up.length)put(up[0][0]);if(f.m.t.length===2&&up.length&&down.length)put(up[0][0],down[0][0])}
   return out;
  }
  // One run, where g is known by its own name.
  function look(s,f){
   const before=gaps;gaps=new Set([...gaps,s.g]);arrivals.length=0;result=null;cost=zero;calls=zero;temporary=zero;report.length=0;
   try{return f()}catch(e){if(!(e instanceof Unknown))throw e;return null}finally{gaps=before}
  }
  /* The sum of x over all runs, where g is what the calls divide. In one run, x is a part
     without g, and terms c * g^a. At each level the shares add up to g or less, or they
     shrink, and that bounds the sum of all g^a. This is the Master Theorem. */
  function whole({how,g,g0},x,N,k){
   x=once(x);
   const levels_=sum(D,one),B=Number(k),rate=how.part&&Number(how.part-1n)/Number(how.part);
   const least=list=>list.filter(Boolean).reduce((a,b)=>a?lower(a,b):b,null),times=(x,c)=>product(x,con(Math.ceil(c*(1+1e-9))));
   // How many runs there are. A call has less than its run, so at most 2*g - 1 runs make calls.
   const runs=least([N,how.some&&how.less&&sum(product(con(k),g0),one),how.some&&how.sum&&sum(product(con(2n*k),g0),one),
    how.some&&rate&&B>1&&(p=>p&&sum(times(p,B*B/(B-1)),one))(power(g0,trim(Math.log(B)/-Math.log(rate))))]);
   if(!runs)return null;
   let rest=zero,out=zero;
   for(const t of x.values()){
    const p=t.m.get(g),others=formula([[t.c,new Map([...t.m].filter(([n])=>n!==g))]]);
    if(!p){rest=sum(rest,others);continue}
    const [a,b,e]=p;if(e)return null;
    let logs=one;for(let i=0;i<Math.ceil(b);i++)logs=product(logs,logarithm(g0));
    if(a<1){const w=a?power(g0,a):one;if(!w)return null;rest=sum(rest,product(others,logs,w));continue}
    const w=power(g0,a),q=rate&&B*Math.pow(rate,a),even=q&&Math.abs(q-1)<1e-9;if(!w)return null;
    const all=least([how.sum&&product(w,levels_),how.half&&times(w,2),how.sum&&rate&&a>1&&times(w,1/(1-Math.pow(rate,a-1))),
     q&&(even?product(w,levels_,con(q===1?1:2)):q<1?times(w,1/(1-q)):(p=>p&&times(p,q/(q-1)))(power(g0,trim(Math.log(B)/-Math.log(rate)))))]);
    if(!all)return null;
    // A run without any g still has size 1.
    rest=sum(rest,others);out=sum(out,product(others,logs,all));
   }
   return sum(out,product(rest,runs));
  }
 }
 function result_(tag){return self.known&&(self.known.hi&&self.known.lo||self.known.bits)?{...self.known,far:new Map([[tag,start()]])}:Z(self.known?.hi||null,self.known?.lo||null,{e:zero,x:new Map([[tag,1]])},{far:new Map([[tag,start()]])})}
 // What the function returns where it makes no call.
 function ends(head){
  let out=null;const saved=result;quiet++;
  try{
   const has=e=>{let y=false;every(e,x=>{if(own(x))y=true});return y},from=new Set();
   for(let n=-1;n<from.size;){n=from.size;every(fn.body,s=>{if(['let','var','set'].includes(s.k)&&(has(s.e)||(()=>{let y=false;every(s.e,x=>{if(x.k==='name'&&from.has(x.name))y=true});return y})()))from.add(s.name)})}
   watch=(v,s)=>{let y=has(s.e);every(s.e,x=>{if(x.k==='name'&&from.has(x.name))y=true});if(!y)out=out?unite(out,range(fn,v)):range(fn,v)};
   try{block(fn.body,head)}finally{watch=null}
  }finally{quiet--;result=saved}
  return out;
 }
}

/* ---- Claims ----
   Written at the end of a header: time O(n log n) space O(1). They are taken out of the
   text before anything else reads it, and every line stays where it is. */
const bad=(line,message,code='Syntax')=>{throw {diagnostic:true,ok:false,code,line,message}};
const heading=/^(?:pure\s+)?((?:halt|nohalt|mayhalt|somehalt|splithalt)\s+)?def\s+([A-Za-z_]\w*)/,wording='Write time O(...) and space O(...) at the end of the header, before the colon.';
function split(source){
 if(typeof source!=='string'||!/\b(?:time|space)\s+O\s*\(/.test(source))return {source,claims:[]};
 const claims=[],lines=source.replace(/\r\n/g,'\n').split('\n');
 lines.forEach((text,i)=>{
  const h=heading.exec(text);if(!h)return;
  const note=text.indexOf('#'),head=note<0?text:text.slice(0,note),at=head.search(/\s+(?:time|space)\s+O\s*\(/);if(at<0)return;
  const line=i+1,claim={name:h[2],line,word:(h[1]||'').trim(),text:head.slice(at).replace(/\s*:\s*$/,'')};let rest=head.slice(at);
  for(let m;m=/^[\s,]*(time|space)\s+O\s*\(/.exec(rest);){
   let depth=1,p=m[0].length;while(p<rest.length&&depth){if(rest[p]==='(')depth++;if(rest[p]===')')depth--;p++}
   if(depth)bad(line,'Close the parenthesis of '+m[1]+' O(...).');
   if(claim[m[1]])bad(line,'Claim the '+m[1]+' once.');
   claim[m[1]]=rest.slice(m[0].length,p-1).trim();rest=rest.slice(p);
  }
  const colon=/^\s*:(\s*)$/.exec(rest);if(!colon)bad(line,wording);
  lines[i]=head.slice(0,at)+':'+colon[1]+(note<0?'':text.slice(note));claims.push(claim);
 });
 return {source:claims.length?lines.join('\n'):source,claims};
}
// Put the claims back. A line can have changed, but not its number.
function restore(source,claims){
 if(!claims.length)return source;
 const lines=source.split('\n');
 for(const c of claims){const text=lines[c.line-1],note=text.indexOf('#'),head=note<0?text:text.slice(0,note),at=head.lastIndexOf(':');lines[c.line-1]=text.slice(0,at)+c.text+text.slice(at)}
 return lines.join('\n');
}
// What stands between the parentheses, as a formula in the inputs of f.
function parse(text,f,line,gaps){
 const tok=text.match(/[A-Za-z_][\w.]*|\d+(?:\.\d+)?|\*\*|\S/g)||[];let at=0;
 const wrong=why=>bad(line,'In O('+text+'): '+why),take=x=>tok[at]===x&&++at,need=x=>take(x)||wrong('expected '+x+(tok[at]?' before '+tok[at]:' at the end')+'.');
 const inputs='The inputs are '+(f.params.map(p=>p.type==='int'?p.name:'len('+p.name+')').join(', ')||'none')+'.';
 const list=n=>f.params.find(p=>p.name===n&&p.type!=='int');
 const plain=x=>x.size===1&&[...x.values()][0].c===1n&&[...x.values()][0].m.size===1&&[...[...x.values()][0].m][0];
 const log=x=>{const names=new Map();for(const t of x.values())for(const [n,[a,b,e]] of t.m)if(e)names.set(n,[1,0,0]);else if(a&&!names.get(n)?.[0])names.set(n,[0,1,0]);else if(b&&!names.has(n)){if(isLog(n))wrong('log log is the smallest of the logs.');names.set(LOG+n,[0,1,0])}return formula([[1n,mono([])],...[...names].map(([n,p])=>[1n,mono([[n,p]])])])};
 const number=()=>{const n=tok[at];if(!/^\d/.test(n||''))wrong('a power is a number, such as n^2.');at++;return Number(n)};
 function total_(){
  let x=many();
  while(tok[at]==='+'||tok[at]==='-'){
   const op=tok[at++],y=many();
   if(op==='+'){x=sum(x,y);continue}
   if(!y.size||constant(y)!==null)continue;   // n - 1 grows like n
   const a=plain(x),b=plain(y),one_=z=>z&&z[1][0]===1&&!z[1][1]&&!z[1][2]&&f.params.some(p=>p.name===z[0]&&p.type==='int');
   if(!one_(a)||!one_(b)||a[0]===b[0])wrong('a difference is one input minus another, such as hi - lo.');
   const gap=a[0]+' - '+b[0];gaps.add(gap);x=size(gap);
  }
  return x;
 }
 function many(){
  let x=powered();
  for(;;){
   if(take('*'))x=product(x,powered());
   else if(take('/')){   // by a number, or by the log of an input
    if(/^\d/.test(tok[at]||'')){number();continue}
    const y=powered(),t=[...y.values()].filter(t=>t.m.size);if(!t.length||t.some(t=>t.m.size>1||[...t.m.values()].some(p=>p[0]||p[2])))wrong('only a number or the log of an input can stand below a line.');
    for(const u of t){const [[n,[,b]]]=u.m;x=product(x,formula([[1n,mono([[n,[0,-b,0]]])]]))}
   }
   else if(tok[at]==='('||/^[A-Za-z_]/.test(tok[at]||''))x=product(x,powered());
   else return x;
  }
 }
 const raised=(x,k)=>{if(!(k>0&&k<=64))wrong('a power goes from more than 0 to 64.');if(Number.isInteger(k)){let y=one;for(let i=0;i<k;i++)y=product(y,x);return y}return power(x,k)||wrong('this power is too large.')};
 const lift=()=>take('^')||take('**'),degree=()=>{if(!take('('))return number();const p=number(),q=take('/')?number():1;need(')');return q?p/q:wrong('a power is a number, such as n^2.')};
 function powered(){
  const n=tok[at];
  if(/^\d/.test(n||'')){
   const k=number();if(!k)wrong('write O(1) for a constant.');
   if(!lift())return con(Math.max(1,Math.ceil(k)));
   const y=take('(')?(x=>(need(')'),x))(total_()):single();   // 2^n
   const m=[];for(const t of y.values()){if(!t.m.size)continue;const [[v,[a,b,e]]]=t.m;if(t.m.size>1||a!==1||b||e)wrong('the exponent is a sum of inputs, such as 2^n.');m.push([v,[0,0,Number(t.c)*Math.log2(k)]])}
   return formula([[1n,mono(m)]]);
  }
  if(n==='log'){
   at++;const k=lift()?number():1,bare=tok[at]!=='(',x=tok[at]==='log'?powered():single();
   if(bare&&(tok[at]==='^'||tok[at]==='**'))wrong('write log(n)^2 or log(n^2).');
   const l=log(x);return raised(l,k*(lift()?degree():1));
  }
  if(n==='sqrt'){at++;return power(single(),.5)}
  const x=single();return lift()?raised(x,degree()):x;
 }
 function single(){
  if(take('(')){const x=total_();need(')');return x}
  const n=tok[at++];
  if(n===undefined)wrong('something is missing at the end.');
  if(n==='len'||n==='largest'){need('(');const xs=tok[at++];need(')');if(!list(xs))wrong(xs+' is not a list or an array that goes into '+f.name+'. '+inputs);return size(n+'('+xs+')')}
  if(/^[A-Za-z_]/.test(n)){
   if(list(n))wrong('write len('+n+') for its length.');
   if(f.params.some(p=>p.name===n))return size(n);
   wrong(n+' is not an input of '+f.name+'. '+inputs);
  }
  wrong('unexpected '+n+'.');
 }
 const x=total_();if(at<tok.length)wrong('unexpected '+tok[at]+'.');return x;
}
const nth=x=>plural(x,'time').replaceAll('\u00a7','');
// The loops behind a formula, the outermost first.
function reasons(report){
 return report.filter(x=>constant(x.trips)===null).slice(0,4).map(x=>x.calls?'The calls on line '+x.line+(x.fn?' of '+x.fn:'')+' go at most '+plural(x.levels,'level')+' deep'+(x.branch>1n?' with '+x.branch+' calls in each run':'')+'.':
  'The loop on line '+x.line+(x.fn?' in '+x.fn:'')+' runs at most '+nth(x.trips)+(x.shared?' in all trips of the loop on line '+x.shared+' together':x.depth?' in each trip of the loop around it':'')+'.'+(x.few?' Few '+x.few+' need that many, because few numbers are prime.':''));
}
/* Check the claims of a program that has passed all other checks. */
function verify(fns,claims,decl){
 const find=n=>fns.find(f=>f.name===n);
 // All concrete instantiations must satisfy the generic declaration.
 const instances=claims.flatMap(c=>{
  const variants=fns.filter(f=>f.sourceName===c.name);
  return variants.length?variants.map(f=>({...c,name:f.name})):[c];
 });
 for(const c of instances){
  const f=find(c.name);if(!f)continue;
  if(['nohalt','somehalt','splithalt'].includes(c.word))bad(c.line,'A '+c.word+' function has runs that never end, so its time has no limit. Claim time and space for a def or a halt def.','TimeBound');
  const gaps=new Set(),want={time:c.time===undefined?null:parse(c.time,f,c.line,gaps),space:c.space===undefined?null:parse(c.space,f,c.line,gaps)};
  let r;try{r=analyze(f,find,decl,{gaps,enough:r=>['time','space'].every(k=>!want[k]||!covers(want[k],r[k]).length)})}
  catch(e){if(!(e instanceof Unknown))throw e;bad(e.at||e.line,(e.about?'In '+e.about+', line '+e.line+': ':'')+e.message+' So the claim about '+(c.time===undefined?'space':'time')+' has no proof.',c.time===undefined?'SpaceBound':'TimeBound')}
  for(const kind of ['time','space'])if(want[kind]&&covers(want[kind],r[kind]).length)
   bad(c.line,'No proof was found that '+(f.sourceName||c.name)+' stays within O('+c[kind]+') '+kind+'. The proved limit is '+big(r[kind])+', at most '+brief(r[kind])+(kind==='time'?' steps':' words')+'. '+(kind==='time'?reasons(r.report).join(' '):''),kind==='time'?'TimeBound':'SpaceBound');
  f.cost=r;
  if(want.time)f.proofs.push('Time · At most '+show(r.time)+' steps for every input, so O('+c.time+').'+(covers(r.time,want.time).length&&big(r.time)!==big(want.time)?' Even '+big(r.time)+' is proved.':''));
  if(want.space)f.proofs.push('Space · At most '+show(r.space)+' words for every input, so O('+c.space+').'+(covers(r.space,want.space).length&&big(r.space)!==big(want.space)?' Even '+big(r.space)+' is proved.':''));
 }
}
// Short enough to read. Small terms are named last.
const brief=x=>x.size<=4?show(x):show(formula(leading(x).map(t=>[t.c,t.m])))+' and smaller terms';
/* ---- Reports ----
   study gives each function its limits, the loops behind them, and what real runs take.
   The limits are proved. How close real runs come to them is measured. */
const Engine=()=>typeof module!=='undefined'&&module.exports?require('./engine.js'):Raptor,Machine=()=>typeof module!=='undefined'&&module.exports?require('./vm.js'):ExactVM;
const sizing=(f,args)=>n=>{
 if(/^(runs|choose)\(/.test(n))return Known.named(n,f,args)??1n<<1000n;
 const at=x=>args[f.params.findIndex(p=>p.name===x)],l=/^(len|largest)\((.*)\)$/.exec(n);let v;
 if(n.includes(' - ')){const [x,y]=n.split(' - ');v=at(x)-at(y);return v>1n?v:1n}
 if(l){const xs=[...at(l[2])];v=l[1]==='len'?BigInt(xs.length):xs.map(x=>BigInt(x)).reduce((s,b)=>{b=b<0n?-b:b;return s>b?s:b},0n)}else v=at(n);
 return v<0n?-v:v>0n?v:1n;
};
function limits_(f,find,decl){
 let r=null,e=null;try{r=limits0(f,find,decl)}catch(x){if(!(x instanceof Unknown))throw x;e=x}
 if(r&&constant(r.time)!==null&&constant(r.space)!==null)return r;
 // Where all large inputs take the same way, a few runs say it all.
 for(const K of [64n,256n])if(Known.alike(f,K)){
  let steps=0,words=0,ok=true;
  for(let n=-K;n<=K&&ok;n++){const M={};let trips=0;const out=Machine().execute([f],[n],{meter:M,trip:()=>++trips>100000});if(out.ok){steps=Math.max(steps,M.steps);words=Math.max(words,M.peak)}else if(out.code!=='Invalid')ok=false}
  if(ok&&steps)return {time:con(steps),space:con(Math.max(1,words)),report:[],alike:K};
  break;
 }
 if(!r)throw e;return r;
}
function limits0(f,find,decl){
 const ints=f.params.filter(p=>decl(p).t==='int').map(p=>p.name),pairs=ints.length<2||ints.length>4?[]:ints.flatMap(a=>ints.filter(b=>b!==a).map(b=>a+' - '+b));
 const looked=new Map();   // what is known about the loops does not depend on how sizes are named
 let r=null,e=null;for(const gaps of [[],...pairs.map(g=>[g])])try{
  const s=analyze(f,find,decl,{gaps:new Set(gaps),looked}),x=leading(s.time);
  // A difference is worth naming where it says more with less.
  if(!r||x.length<leading(r.time).length&&x.every(t=>[...t.m.keys()].every(n=>n===gaps[0]))||key2_(s.time)===key2_(r.time)&&leading(s.space).length<leading(r.space).length)r=s;
 }catch(x){if(!(x instanceof Unknown))throw x;e??=x}
 if(!r)throw e;return r;
}
const key2_=x=>show(x);
// Runs with larger and larger inputs. Of each size, the run that comes closest to its limit counts.
function measure(fns,f,r,{decl,budget=800,most_=400000}={}){
 const V=Machine(),end=Date.now()+budget,points=[];let seed=11;const next=m=>{seed=(seed*48271)%2147483647;return seed%m};
 const domain=p=>{const d=decl(p);return [d.lo,d.hi]},fit=(v,[lo,hi])=>lo!==null&&lo!==undefined&&v<lo?lo:hi!==null&&hi!==undefined&&v>hi?hi:v;
 const ways=[s=>s,s=>s-1n,s=>s*618n/1000n+1n,s=>s/2n,()=>1n,()=>0n,s=>-s,s=>2n*s+1n],kinds=[(i,n)=>i,(i,n)=>n-i,()=>0,(i,n)=>n,(i,n)=>next(n+1),(i,n)=>i%2];
 if(!f.params.length)kinds.length=1;
 let before='';const fib=[1n,1n];while(fib.at(-1)<1n<<64n)fib.push(fib.at(-1)+fib.at(-2));
 for(let k=2;k<=64&&Date.now()<end;k++){
  const s=1n<<BigInt(k);let best=null,over=false;const tries=[];
  if(!f.params.length)tries.push([]);
  else for(let i=0;i<48;i++){
   // First all inputs as large as this size, then mixtures.
   const kind=kinds[i%kinds.length];
   tries.push(f.params.map((p,j)=>{
    const d=decl(p),way=ways[i<ways.length?j===0?0:i:next(ways.length)];
    // Neighbours in the Fibonacci numbers are the slowest for a chain of remainders, and among many numbers there is a prime.
    if(d.t==='int')return fit(i===1?fib[Math.max(0,fib.findIndex(x=>x>s)-1-(f.params.length===2?j:f.params.length-1-j))]??1n:i>=ways.length&&j===0&&i%2?s-BigInt(next(Number(s>200n?200n:s))):way(s),domain(p));
    const cap=Number(d.exact??d.cap),n=d.exact?cap:Math.min(cap,k>16?65536:Number(s)),cells=d.t.startsWith('text')?[0n,255n]:d.cells||[null,null];
    return Array.from({length:n},(_,x)=>fit(BigInt(kind(x,n)),cells));
   }));
  }
  const shape=tries.map(a=>a.map(x=>typeof x==='bigint'?x:x.length+':'+x.slice(0,9)).join()).join(';');if(shape===before)break;before=shape;
  for(const args of tries){
   if(Date.now()>end)break;
   const M={};let trips=0;const out=V.execute(fns.slice(0,fns.indexOf(f)+1),args,{meter:M,trip:()=>(over=(M.steps||0)>most_||++trips>most_),writeLine:()=>{},writeInt:()=>true,readByte:()=>-1});
   if(over)break;if(!out.ok&&out.code==='Invalid')continue;
   const at=sizing(f,args),limit=evaluate(r.time,at),room=evaluate(r.space,at),share=M.steps/limit;
   if(!best||limit>best.limit*4||limit*4>best.limit&&share>best.share)best={size:s,args:Engine().given(f,args),full:args,steps:M.steps,limit,share,words:M.peak,room};
  }
  if(over)break;if(best&&best.limit!==points.at(-1)?.limit)points.push(best);if(!f.params.length)break;
 }
 return points;
}
/* Do real runs grow as fast as the limit? The share of the limit that they use stays
   up when the sizes grow, or it falls. */
function judge(points){
 if(!points.length)return {kind:'none'};
 const last=points.at(-1),tail=points.slice(-Math.max(3,points.length>>1)),grew=last.limit>=2*points[0].limit;
 if(points.length<3||!grew)return {kind:'small',last};
 const top=Math.max(...tail.map(p=>p.share)),end=Math.max(...tail.slice(-2).map(p=>p.share));
 return {kind:end>=.7*top||end>=.5?'reached':'falling',last,share:end};
}
/* ---- Both sides ----
   The limit from above holds for every input. The limit from below holds for every input of
   a family that has no largest member. Where both grow alike, the growth is exact: Θ. */
const theta=x=>'\u0398'+big(x).slice(1),omega=x=>'\u03a9'+big(x).slice(1);
const atleast=x=>{   // factors are rounded down
 const cut=c=>{const v=Number(c[0])/Number(c[1]);if(v>=100)return Math.floor(v*(1-1e-12));const k=10**(2-Math.floor(Math.log10(v)));return Number((Math.floor(v*(1-1e-12)*k)/k).toPrecision(3))};
 const ts=Below().terms(x).filter(([c])=>c[0]>0n).map(([c,m])=>({c:c[1]===1n&&c[0]<1000000n?Number(c[0]):cut(c),m:mono([...m])})).filter(t=>weight(t.m)>=0);
 return order(ts).slice(0,4).map(({c,m})=>{const t=term(m,c===1?1n:2n);return !t?String(c):c===1?t:c+(/^\d/.test(t)?' * ':' ')+t}).join(' + ')||'0';
};
/* The same growth by the length of the input: a number with d digits is about 2^d. The
   digits are binary. The length of an array is a length already. */
function bylength(x){
 const one_=([n,[a,b,e]])=>{
  if(/^len\(/.test(n)||/^log len\(/.test(n))return term(mono([[n,[a,b,e]]]));
  if(isLog(n))return b===1?'log digits('+inner(n)+')':'log(digits('+inner(n)+'))^'+b;
  const d='digits('+n+')',r=ratio(a),up_=!r?said(a)+' '+d:(r[0]===1?'':r[0]+' ')+d+(r[1]===1?'':' / '+r[1]),parts=[];
  if(e)parts.push((e===1?'2':said(Math.pow(2,e)))+'^(2^'+d+')');
  if(a)parts.push('2^'+(a===1?d:'('+up_+')'));
  if(b>0)parts.push(b===1?d:d+'^'+b);
  return parts.join(' * ')+(b<0?(parts.length?'':'1')+' / '+(b===-1?d:d+'^'+-b):'');
 };
 return order(leading(x)).map(t=>[...t.m].map(one_).join(' * ')||'1').join(' + ')||'1';
}
const plainly=words=>words.slice(0,-1).join(', ')+(words.length>1?' and ':'')+words.at(-1);
// r: the limits from above, or null if there are none.
function sides(f,find,decl,r){
 const L=Below(),from=(k,x)=>{try{return args=>L.member(f,decl,x,args)?L.value(x[k],sizing(f,args)):null}catch{return null}},fits=(k,x)=>!r?['']:constant(r[k])!==null?[]:covers(L.formula(x),r[k]).map(t=>key(t.m)),s=L.search(f,find,decl,fits),out={};
 for(const k of ['time','space']){
  const flat=r&&constant(r[k])!==null,x=s?.[k],low=flat?null:x?.[k],exact=!!(flat||low&&s.reached[k]),more=low?s.parts[k].slice(1):[],wild=r&&[...r[k].values()].some(t=>[...t.m.values()].some(p=>p[2]));
  const grows=low&&heavier(low);
  out[k]={exact,from:low?from(k,x):null,big:r?exact?theta(r[k]):big(r[k]):null,most:r?show(r[k]):null,least:low?atleast(low):null,grows:low?omega(L.formula(low)):null,when:low?plainly(x.words):null,every:!!(flat||low&&x.family.plain),also:more.map(y=>({least:atleast(y[k]),when:plainly(y.words)})),
   limit:r?worst(r[k],reaches(f,decl)):null,
   length:r?(exact&&!(wild&&!x?.family.plain)?'\u0398(':'O(')+bylength(r[k])+')':grows?'\u03a9('+bylength(L.formula(low))+')':null};
 }
 // The calls are counted exactly, for every input.
 if(r?.exact&&!out.time.exact){
  const {name,runs,closed,most,least}=r.exact,x=k=>formula([[k,mono([[name,[1,0,0]]])]]),old=out.time;
  out.time={exact:true,from:args=>evaluate(x(least),sizing(f,args)),big:theta(x(1n)),most:show(x(most)),least:show(x(least)),grows:omega(x(1n)),when:null,every:true,also:[],
   length:closed?.length?closed.length:closed?null:null,rule:closed?.kind==='choose'?null:Known.rule(f),growth:closed?.growth||(closed?null:old.big&&runs+' = '+old.big)};
 }
 const room=r?.exact?.space;
 if(room&&!out.space.exact){
  const old=out.space,h=room.held,least=h&&formula([...room.lead.values()].map(t=>[1n,t.m])),first=h&&[...room.lead.values()][0],shown=h&&said_(h.least)+' '+term(first.m);
  const tight=!covers(room.lead,room.most).length,exact=tight&&!!h;
  out.space={...old,exact,big:exact?theta(room.lead):big(room.most),most:brief(room.most),...h?{least:shown,grows:omega(room.lead),when:h.when,also:[],from:null}:{},length:(exact?'\u0398(':'O(')+bylength(room.lead)+')'};
 }
 return out;
}
const said_=x=>Number(x.toPrecision(2));
/* What a run costs in trips of the loops without a limit, for runs of fewer than 2^64 trips.
   A trip costs something, so there is a limit from below as well. */
function priced(f,find,decl,line,ending){
 let r=null;if(ending)ENDING=true;else FREE=true;try{r=limits_(f,find,decl)}catch(e){if(!(e instanceof Unknown))throw e}finally{FREE=false;ENDING=false}
 if(ending)return r&&{ending,most:brief(r.time),big:big(r.time),space:big(r.space),at:args=>evaluate(r.time,sizing(f,args))};
 const l=Below().attempt(f,find,decl,{plain:true,free:line});
 const counts=x=>x&&[...x.values()].some(t=>[...t.m.keys()].some(n=>n.startsWith('trips(')))?x:null;
 const low=counts(l?.time)&&atleast(l.time);
 if(!counts(r?.time)&&!low)return null;
 return {most:counts(r?.time)?brief(r.time):null,big:counts(r?.time)?big(r.time):null,space:r?big(r.space):null,least:low,at:r&&(args=>n=>evaluate(r.time,m=>/^trips\(/.test(m)?n:sizing(f,args)(m)))};
}
/* Some functions end for some inputs only. The halting machine knows for which, and there
   the time has a limit. Where it proves that a run never ends, no limit exists. */
const Machine_=()=>typeof module!=='undefined'&&module.exports?require('./halt.js'):typeof Halting==='undefined'?null:Halting;
/* n >= 2 and n leaves 2 when divided by 3: a whole class of remainders that comes back to
   itself, never smaller, and never passes the test that ends the loop. */
function stays(f,when){
 const m=/^(\w+) >= (\d+) and \1 leaves (\d+) when divided by (\d+)$/.exec(when),o=/^(\w+) >= (\d+) and \1 is (even|odd)$/.exec(when);if(!m&&!o)return false;
 const [n,from,r,M]=m?[m[1],BigInt(m[2]),BigInt(m[3]),BigInt(m[4])]:[o[1],BigInt(o[2]),o[3]==='odd'?1n:0n,2n],P=Beyond().place(f);
 if(!P||P.recur||f.params.length!==1)return false;
 for(const [x,at] of P.start)if(at===n){const d=Known.driven(P.s);if(!d||!d.names.includes(x))continue;
  const c=Known.classes(P.s,x,d.B,{nodes:1200,limit:1n<<14n});if(c?.stay.some(k=>k.side===1n&&M%k.M===0n&&r%k.M===k.r&&from>=k.M*k.q0+k.r))return true}
 return false;
}
// The numbers that such words speak of, if they are few: '1 <= n <= 2', 'n is 3 to 7, 10 or 12'.
function few(when,most=4000){
 let lo=null,hi=null,list=null;const rest=[],up=v=>{hi=hi===null||v<hi?v:hi},down=v=>{lo=lo===null||v>lo?v:lo};
 for(const p of when.split(' and ')){let m;
  if(m=/^(-?\d+) <= \w+ <= (-?\d+)$/.exec(p)){down(BigInt(m[1]));up(BigInt(m[2]))}
  else if(m=/^\w+ (<=|>=|<|>|==) (-?\d+)$/.exec(p)){const v=BigInt(m[2]);if(m[1]==='<=')up(v);else if(m[1]==='<')up(v-1n);else if(m[1]==='>=')down(v);else if(m[1]==='>')down(v+1n);else{down(v);up(v)}}
  else if(m=/^\w+ is (-?\d.*)$/.exec(p)){const xs=[];for(const w of m[1].split(/, | or /)){const r=/^(-?\d+)(?: to (-?\d+))?$/.exec(w);if(!r||xs.length>most)return null;for(let v=BigInt(r[1]);v<=BigInt(r[2]??r[1])&&xs.length<=most;v++)xs.push(v)}if(xs.length>most)return null;list=list?list.filter(v=>xs.includes(v)):xs}
  else if(m=/^\w+ is (even|odd)$/.exec(p)){const odd=m[1]==='odd';rest.push(v=>v%2n!==0n===odd)}
  else if(m=/^\w+ leaves ([\d, or]+) when divided by (\d+)$/.exec(p)){const k=BigInt(m[2]),rs=m[1].split(/, | or /).map(BigInt);rest.push(v=>rs.includes(((v%k)+k)%k))}
  else return null;
 }
 if(!list){if(lo===null||hi===null||hi-lo>BigInt(most))return null;list=[];for(let v=lo;v<=hi;v++)list.push(v)}
 return list.filter(v=>(lo===null||v>=lo)&&(hi===null||v<=hi)&&rest.every(t=>t(v)));
}
// What the halting machine says about the inputs, as tests of a program.
const conditions=when=>when.split(' and ').map(p=>{
 let m;const neg=v=>v[0]==='-'?'0 - '+v.slice(1):v,any=xs=>xs.length>1?'('+xs.join(' or ')+')':xs[0];
 if(m=/^(\w+) is (even|odd)$/.exec(p))return m[1]+' % 2 '+(m[2]==='even'?'==':'!=')+' 0';
 if(m=/^(\w+) leaves ([\d, or]+) when divided by (\d+)$/.exec(p))return any(m[2].split(/, | or /).map(r=>'(('+m[1]+' % '+m[3]+') + '+m[3]+') % '+m[3]+' == '+r));
 if(m=/^(\w+) is (-?\d+(?:(?:, | or )-?\d+)*)$/.exec(p))return any(m[2].split(/, | or /).map(v=>m[1]+' == '+neg(v)));
 return p.replace(/(<=|>=|<|>|==|!=) -(\d+)$/,'$1 0 - $2');
});
function ending(source,f){
 const R=Engine(),H=Machine_();if(!H)return null;
 let d;try{d=H.decide(source,{entry:f.name})}catch(e){if(!e?.diagnostic)throw e;return null}
 if(!d.ok)return null;
 const lines=source.split('\n'),next=lines.findIndex((l,i)=>i>=f.line&&heading.test(l)),own=lines.slice(0,next<0?undefined:next),cases=[];
 const ways=d.halts.flatMap(h=>h.when.split(', or ').map(when=>({when})));
 for(const [i,h] of ways.entries()){
  // A few inputs that end: their runs say it all.
  const list=f.params.length===1&&f.params[0].type==='int'&&few(h.when);
  if(list&&list.length){
   const all=R.compile(source),fns=all.slice(0,all.findIndex(g=>g.name===f.name)+1);let steps=0,words=0,ok=true,left=3e6;
   for(const n of list){const M={};const out=Machine().execute(fns,[n],{meter:M,trip:()=>(M.steps||0)>left});if(!out.ok&&out.code!=='Invalid'){ok=false;break}if(out.ok){steps=Math.max(steps,M.steps);words=Math.max(words,M.peak);left-=M.steps}}
   if(ok&&steps){cases.push({when:h.when,...sides(fns.find(g=>g.name===f.name),n=>fns.find(g=>g.name===n),R.decl,{time:con(steps),space:con(Math.max(1,words)),report:[]})});for(const k of ['time','space'])delete cases.at(-1)[k].from;continue}
  }
  const parts=conditions(h.when);
  if(i>5||h.when==='always'||!parts.every(p=>/^\(.* == .* or .* == .*\)$/.test(p)||/^[\w+*%() -]+ (==|!=|<=|>=|<|>) [\w+* -]+$/.test(p))){const none={big:null,grows:null,least:null,also:[]};if(h.when!=='always')cases.push({when:h.when,time:none,space:none});continue}
  // The residual may diverge outside this case. The modular conditions
  // below enter the cost proof only after the residual has been parsed.
  const text=[...own];text[f.line-1]='mayhalt '+text[f.line-1].replace(/^(halt|nohalt|mayhalt|somehalt|splithalt)\s+/,'').replace(/\)\s*(->[^:]*?)?\s+when\s[^:]*:/,(_,t)=>')'+(t?' '+t.trim():'')+':');const harder=parts.filter(p=>/%| or /.test(p));text.splice(f.line,0,...parts.filter(p=>!harder.includes(p)).map(p=>'    require '+p));
  try{
   const fns=R.compile(text.join('\n')),find=n=>fns.find(g=>g.name===n),g=find(f.name);if(!g)continue;
   // A header cannot say these, but the program keeps to them all the same.
   for(const p of harder)g.requires.push({e:R.compile('def test('+f.params.map(x=>x.name+': int').join(', ')+') -> int:\n    if '+p+':\n        return 1\n    return 0\n')[0].body[0].e,line:f.line});
   let r=null;try{r=limits_(g,find,R.decl)}catch(e){if(!(e instanceof Unknown))throw e;r=trapped(text.join('\n'),fns,g)}
   const both=sides(g,find,R.decl,r);for(const k of ['time','space'])delete both[k].from;
   cases.push({when:h.when,...both});
  }catch(e){if(!(e instanceof Unknown)&&!e?.diagnostic)throw e}
 }
 return {cases,never:d.never.flatMap(x=>x.when.split(', or ')).concat(d.unknown.filter(w=>stays(f,w))),open:d.unknown.filter(w=>!stays(f,w))};
}
/* A run ends, or it comes to a trap, within a limit. So a run that ends keeps to that limit. */
function trapped(source,fns,f){
 if(fns.at(-1)!==f)return null;
 const T=Trap().settle(f,source,{R:Engine(),limits:limits_});if(!T)return null;
 let time=T.cases.map(c=>c.r.time).reduce(most,con(1n)),space=T.cases.map(c=>c.r.space).reduce(most,con(1n));
 if(T.between!==null)for(let n=1n-T.between;n<T.between;n++){const M={};const out=Machine().execute(fns,[n],{meter:M,trip:()=>(M.steps||0)>100000});if(out.ok){time=most(time,con(M.steps));space=most(space,con(M.peak))}else if(out.code!=='Invalid')return null}   // stopped: who knows how long it takes
 return {time,space,report:[]};
}
/* The proved time and memory of one function, for each group of inputs that end. Memory is
   counted in words, and halt.js prints this next to its proof. */
function proved(source,name){
 const f=study(source,{runs:false}).functions.find(f=>f.name===name);if(!f)return [];
 const one=(b,when)=>({when,word:f.word,time:b.time.most&&{big:b.time.big,exact:b.time.exact,most:b.time.most,limit:b.time.limit},space:b.space.most&&{big:b.space.big,exact:b.space.exact,most:b.space.most,limit:b.space.limit}});
 return f.ends?f.ends.cases.map(c=>one(c,c.when)):[one(f.both,'always')];
}
const spoken=p=>{
 const all=(b,unit)=>!b?null:b.big+', at most '+(b.limit!=null?commas(b.limit)+' '+(b.limit===1n?unit.slice(0,-1):unit)+(unit==='words'&&p.word?' ('+bytes(b.limit,p.word)+')':''):b.most+' '+(b.most==='1'?unit.slice(0,-1):unit));
 return ['Time    '+(all(p.time,'steps')||'no limit was found'),'Memory  '+(all(p.space,'words')||'no limit was found')];
};
const heavier=x=>Below().heavy(x)>0;
const number=x=>x>=1e6?Number(x.toPrecision(3)).toExponential().replace('e+',' * 10^'):String(Math.round(x)).replace(/\B(?=(\d{3})+$)/g,',');
function study(source,{runs=true,budget=800,beyond=runs}={}){
 const R=Engine(),{claims,source:source_}=split(source),fns=R.compile(source),find=n=>fns.find(f=>f.name===n),out=[];
 for(const f of fns){
  const one_={name:f.name,...(f.sourceName?{sourceName:f.sourceName}:{}),line:f.line,word:wide(f,R.decl),inputs:f.params.filter(p=>!p.out&&!p.hide).map(p=>p.name),claim:claims.find(c=>c.name===(f.sourceName||f.name))||null};out.push(one_);
  let r=null;try{r=f.cost||limits_(f,find,R.decl)}catch(e){if(!(e instanceof Unknown))throw e;one_.unknown={line:e.at||e.line,message:(e.about?'In '+e.about+', line '+e.line+': ':'')+e.message}}
  one_.both=sides(f,find,R.decl,r);if(!r){for(const k of ['time','space'])delete one_.both[k].from;const e=ending(source_,f);if(e&&(e.cases.length||e.never.length)){one_.ends=e;if(e.open.length&&Beyond().sure(f))e.sure=true}
   const all=e&&(e.cases.length||e.never.length)&&!e.open.length;
   if(!all&&!one_.unknown.about&&!one_.ends?.sure){
    const T=Trap().settle(f,source_,{R,limits:limits_});
    if(T){
     one_.ends??={cases:[],never:[],open:['always']};one_.ends.sure=true;
     const minus=t=>t.replace(/\(?\b0 - (\d+)\)?/g,'-$1'),say=(k,x)=>T.cases.map(c=>brief(c.r[k])+x+(c.when?' when '+minus(c.when):'')).join(' and '),or=T.traps.map(minus).join(', or ');
     one_.beyond={kind:'decided',line:T.line,lines:[['proved','Every input is decided. After at most '+say('time',' steps')+' a run has ended, or it has come to a point where '+or+'. Every trip keeps that true, so it never ends then.'+(T.between===null?'':T.between===1n?' The run for '+f.params[0].name+' = 0 was made.':' The runs for '+f.params[0].name+' from '+(1n-T.between)+' to '+(T.between-1n)+' were all made.')],['proved','A run that ends uses at most '+say('space',' words')+'.']]};
     one_.limit=T.cases.map(c=>({...c.when?{when:minus(c.when)}:{},time:big(c.r.time),space:big(c.r.space)}));continue;
    }
   }
   if(beyond&&!one_.unknown.about&&!all){
    const F=Beyond().look(f,{fns,line:one_.unknown.line,...typeof beyond==='number'?{time:beyond}:{}});if(F){const p=priced(f,find,R.decl,F.line,F.kind==='decided');one_.beyond={lines:Beyond().say(F),kind:F.kind,line:F.line};if(p)one_.beyond.price={ending:!!p.ending,most:p.most,big:p.big,least:p.least,space:p.space}}
   }
   continue}
  Object.assign(one_,{time:big(r.time),steps:show(r.time),space:big(r.space),words:show(r.space),why:r.alike?['Every input from '+r.alike+' up takes the same steps as '+r.alike+', and every one from -'+r.alike+' down the same as -'+r.alike+'. The inputs between were all run.']:reasons(r.report)});
  if(runs&&fns.every(g=>!g.fields)){one_.points=measure(fns,f,r.exact?{...r,time:formula([[r.exact.most,mono([[r.exact.name,[1,0,0]]])]]),space:r.exact.space?.most||r.space}:r,{decl:R.decl,budget});const j=judge(one_.points);for(const p of one_.points)for(const [k,n] of [['time','least'],['space','fewest']])if(one_.both[k].from)p[n]=one_.both[k].from(p.full);one_.match=j.kind;if(j.share!==undefined)one_.share=j.share}
  for(const k of ['time','space'])delete one_.both[k].from;
 }
 squeeze(source_,out);
 if(fns.some(f=>f.params.some(p=>p.hide)))(function tidy(x){for(const k of Object.keys(x))if(typeof x[k]==='string')x[k]=R.plainly(x[k]);else if(x[k]&&typeof x[k]==='object')tidy(x[k])})(out);
 return {ok:true,functions:out};
}
/* With a range for every input, smart.js often finds one for every other number too, and
   then a number that seemed to grow takes one word. The lower limit of the two counts. */
const Smart_=()=>typeof module!=='undefined'&&module.exports?require('./smart.js'):typeof Smart==='undefined'?null:Smart;
function squeeze(source,out){
 const R=Engine(),S=Smart_(),some=out.filter(f=>!f.ends&&['time','space'].some(k=>f.both?.[k]?.limit!=null&&f.both[k].limit>1000n));if(!some.length||!S)return;
 try{
  const r=S.find(source,{effort:60000}),fns=R.compile(r.error?source:r.source),find=n=>fns.find(f=>f.name===n);
  for(const o of some){const f=find(o.name);let x=null;if(f)try{REACH=reaches(f,R.decl);x=limits_(f,find,R.decl)}finally{REACH=null}
   if(x)for(const k of ['time','space']){const w=worst(x[k],reaches(f,R.decl)),b=o.both[k];if(w!==null&&b.limit!=null&&w<b.limit)b.limit=w}}
 }catch(e){if(!(e instanceof Unknown)&&!e?.diagnostic)throw e}
}
const verdicts={reached:p=>'Real runs grow as fast as this limit.',falling:p=>'Real runs stay further and further below this limit. Either it is loose, or the worst inputs were not among the ones tried.',small:()=>'There is not enough growth to compare.',none:()=>'No run was possible.'};
const given=args=>{const s=args.map(x=>typeof x==='bigint'?String(x).length>24?'(a number with '+digits(x<0n?-x:x)+' bits)':String(x):x.length>6?'['+x.length+' elements]':JSON.stringify(x.map(Number))).join(', ');return s||'no input'};
const counted=(x,word)=>number(x)+' '+word+(x===1?'':'s');
// The growth of every function in one line each, without runs. Nothing has to be written for it.
const growth=source=>brief_(study(source,{runs:false}).functions.map(f=>f.sourceName?{...f,name:f.sourceName}:f)),brief_=list=>list.map(f=>{
 const say=k=>{const b=f.both[k];return b.big?b.big+(b.exact||!b.grows||b.grows==='\u03a9(1)'?'':', at least '+b.grows):b.grows&&b.grows!=='\u03a9(1)'?'at least '+b.grows:'no limit found'};
 if(f.ends){const say=(c,k)=>c[k].big?c[k].big+(c[k].exact||!c[k].grows||c[k].grows==='\u03a9(1)'?'':', at least '+c[k].grows):c[k].grows?'at least '+c[k].grows:'no limit found';return {name:f.name,ends:f.ends.cases.map(c=>({when:c.when,time:say(c,'time'),space:say(c,'space'),length:c.time.length})),never:f.ends.never,...(f.ends.open.length?{open:f.ends.open}:{}),...(f.ends.sure?{decided:true}:{}),...(f.limit?{limit:f.limit}:{})}}
 return {name:f.name,time:say('time'),space:say('space'),...(f.both.time.length?{length:f.both.time.length}:{})};
});
const labels={open:'unsolved',known:'known',proved:'proved',run:'checked',expected:'expected'};
function further(b){
 if(!b)return [];const out=[],p=b.price,put=(l,t)=>{let line='  '+l.padEnd(10);for(const w of t.split(' ')){if(line.length+w.length>110&&line.trim()){out.push(line.trimEnd());line=' '.repeat(12)}line+=w+' '}out.push(line.trimEnd())};
 for(const [k,t] of b.lines)put(labels[k],t);
 if(p?.ending)put('cost','A run that ends takes time '+p.big+' and space '+p.space+': at most '+p.most+' steps.');
 else if(p)put('cost','Where trips('+b.line+') is the number of trips of the loop on line '+b.line+', a run that ends takes '+[p.least&&'at least '+p.least+' steps',p.most&&'at most '+p.most+' steps',p.space&&'space '+p.space].filter(Boolean).join(', ')+'.');
 return out;
}
function report(r){
 return r.functions.map(f=>{
  const head=f.name+'('+f.inputs.join(', ')+')';
  const p=f.points?.at(-1),lines=[head];
  const inputs=c=>c==='always'?'for every input':'when '+c,both=(all,when)=>{for(const [k,unit] of [['time','steps'],['space','words']]){
   const b=all[k];
   lines.push('  '+k.padEnd(8)+(b.big?b.big+(b.exact?'':b.grows&&b.grows!=='\u03a9(1)'?', and at least '+b.grows:''):b.grows&&b.grows!=='\u03a9(1)'?'at least '+b.grows+'. No limit from above was found':'no limit was found')+(f.claim?.[k]?'   claimed O('+f.claim[k]+')':''));
   if(b.most)lines.push('          at most  '+b.most+' '+(b.most==='1'?unit.replace(/s$/,''):unit)+(when?' '+inputs(when):' for every input'));
   if(b.least&&b.least!=='0'&&b.grows!=='\u03a9(1)')lines.push('          at least '+b.least+' '+(b.least==='1'?unit.replace(/s$/,''):unit)+(b.when?' when '+b.when:' for every input'));
   if(b.limit!=null&&b.most!==String(b.limit))lines.push('          never more than '+commas(b.limit)+' '+unit+(k==='space'&&f.word?' ('+bytes(b.limit,f.word)+')':'')+' with these ranges');
   if(b.rule)lines.push('  where   '+b.rule);
   if(b.growth)lines.push('          '+(b.growth.includes('=')?b.growth:b.big.slice(2,-1)+' = '+b.growth));
   for(const x of b.also)lines.push('          at least '+x.least+' '+unit+' when '+x.when);
  }};
  if(f.ends){
   for(const c of f.ends.cases){lines.push('  ends    '+inputs(c.when));both(c,c.when)}
   for(const w of f.ends.never)lines.push('  never ends '+inputs(w));
   if(f.ends.open.length&&f.beyond?.kind!=='decided')lines.push('  open    '+f.ends.open.map(inputs).join(', '));
   if(f.ends.cases.length||!f.ends.open.length)return lines.concat(further(f.beyond)).join('\n');
  }
  if(f.beyond?.kind==='decided')return lines.concat(further(f.beyond)).join('\n');
  both(f.both);
  const by=['time','space'].filter(k=>f.both[k].length&&!/\((1|len\([^()]*\))\)$/.test(f.both[k].length)).map(k=>k+' '+f.both[k].length);
  if(by.length)lines.push('  length  '+by.join(', '));
  if(f.unknown){lines.push('  why     Line '+f.unknown.line+': '+f.unknown.message);return lines.concat(further(f.beyond)).join('\n')}
  f.why.forEach((w,i)=>lines.push((i?'          ':'  why     ')+w));
  if(p){const known=f.both.time.exact;lines.push('  real    '+(known&&f.match==='falling'?'These runs stay between the two limits.':verdicts[f.match]()));for(const q of f.points.filter((_,i,a)=>a.length<=5||(a.length-1-i)%Math.ceil(a.length/5)===0))lines.push('          '+given(q.args)+': '+counted(q.steps,'step')+', proved '+(q.least!=null?number(q.least)+' to ':'at most ')+number(q.limit)+'. '+counted(q.words,'word')+', proved '+(q.fewest!=null?number(q.fewest)+' to ':'at most ')+number(q.room)+'.')}
  return lines.join('\n');
 }).join('\n\n');
}
return {analyze,show,big,covers,leading,term,order,formula,mono,con,size,sum,product,power,logarithm,exponential,evaluate,constant,Unknown,most,split,restore,parse,verify,reasons,plural,study,report,given,measure,judge,sizing,sides,growth,worst,reaches,proved,spoken,summary:brief_,bylength,atleast,limits:limits_};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Cost;
