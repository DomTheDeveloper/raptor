/* How much time and memory does a function need at least? cost.js proves what no run goes
   past. This file proves the other side for a family of inputs, such as every n from 64 up,
   every prime n, or every list of zeros. Where both sides grow alike, the growth is exact.
   A run is followed with letters for its inputs. A number is a polynomial in them, and a
   path keeps facts, polynomials that are never negative. What has no polynomial gets a
   letter of its own, with facts about it. A loop is followed for one trip from any state.
   That shows how fast its test can come to an end, so how many trips there are at least. */
const Least=(()=>{
'use strict';
const node=typeof module!=='undefined'&&module.exports,Of=()=>node?require('./cost.js'):Cost,Known=node?require('./theory.js'):Theory;
class Open extends Error{}
const quit=why=>{throw new Open(why)};

/* ---- Fractions and polynomials ---- */
const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a};
const Q=(p,q=1n)=>{if(q<0n){p=-p;q=-q}const g=gcd(p,q)||1n;return [p/g,q/g]};
// Most of them are whole numbers, and those have nothing to cancel.
const qa=(x,y)=>x[1]===1n&&y[1]===1n?[x[0]+y[0],1n]:Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),qm=(x,y)=>x[1]===1n&&y[1]===1n?[x[0]*y[0],1n]:Q(x[0]*y[0],x[1]*y[1]),qd=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),qn=x=>[-x[0],x[1]],qc=(x,y)=>{const d=x[0]*y[1]-y[0]*x[1];return d<0n?-1:d>0n?1:0},qv=x=>Number(x[0])/Number(x[1]),Z=[0n,1n],I=[1n,1n];
const qdown=x=>{if(!Number.isFinite(x))quit('range');if(Number.isSafeInteger(x))return [BigInt(x),1n];return x>=2**52?Q(BigInt(Math.floor(x*(1-1e-12)))):Q(BigInt(Math.floor(x*(1-1e-12)*2**40)),1n<<40n)};   // for x >= 0
const near=x=>Number.isInteger(x)&&x<1e6&&x>-1e6?x:Math.abs(x-Math.round(x*1e6)/1e6)<1e-10?Math.round(x*1e6)/1e6:Math.round(x*1e9)/1e9;
const mono=es=>new Map(es.filter(([,p])=>p[0]||p[1]||p[2]).map(([n,p])=>[n,p.map(near)]).sort((x,y)=>x[0]<y[0]?-1:x[0]>y[0]?1:0));
const key=m=>{if(m.key===undefined){let s='';for(const [n,[a,b,e]] of m)s+=n+'^'+a+'^'+b+'^'+e+'*';m.key=s}return m.key};   // a product of powers never changes
const poly=list=>{const out=new Map();for(const [c,m] of list){const k=key(m),o=out.get(k),v=o?qa(o.c,c):c;if(v[0])out.set(k,{c:v,m});else out.delete(k)}return out};
const terms=x=>[...x.values()].map(t=>[t.c,t.m]);
const none=new Map(),con=c=>{const q=typeof c==='bigint'?[c,1n]:c;return q[0]?new Map([['',{c:q,m:none}]]):new Map()},one=con(1n),zero=con(0n);
const atom=(n,p=[1,0,0])=>poly([[I,mono([[n,p]])]]);
const add=(...xs)=>poly(xs.flatMap(terms)),scale=(x,q)=>q[0]?new Map([...x].map(([k,t])=>[k,{c:qm(t.c,q),m:t.m}])):zero,neg=x=>scale(x,[-1n,1n]),sub=(x,y)=>add(x,neg(y));
const joined=(x,y)=>{
 if(!y.size)return x;if(!x.size)return y;
 const out=new Map(x);for(const [n,[a,b,e]] of y){const p=out.get(n);out.set(n,p?[p[0]+a,p[1]+b,p[2]+e]:[a,b,e])}
 return tidy(out);
};
const divided=(x,y)=>{   // x / y
 if(!y.size)return x;
 const out=new Map(x);for(const [n,[a,b,e]] of y){const p=out.get(n);out.set(n,p?[p[0]-a,p[1]-b,p[2]-e]:[-a,-b,-e])}
 return tidy(out);
};
const tidy=out=>{   // Often nothing is left over and the names are in order already.
 let last='';for(const [n,[a,b,e]] of out){if(n<=last||!(a||b||e))return mono([...out]);last=n}
 for(const [n,[a,b,e]] of out)if(!Number.isInteger(a)||!Number.isInteger(b)||!Number.isInteger(e))return mono([...out]);
 return out;
};
const over=m=>new Map([...m].map(([n,p])=>[n,p.map(v=>-v)]));
const mul=(x,y)=>{if(x.size*y.size>400)quit('size');return poly(terms(x).flatMap(([c,m])=>terms(y).map(([d,k])=>[qm(c,d),joined(m,k)])))};
const constant=x=>x.size===0?Z:x.size===1&&x.has('')?x.get('').c:null;
const same=(x,y)=>x===y||x.size===y.size&&[...x].every(([k,t])=>{const u=y.get(k);return u&&u.c[0]===t.c[0]&&u.c[1]===t.c[1]});
const names=x=>{const s=new Set();for(const t of x.values())for(const n of t.m.keys())s.add(n);return s};
const text=x=>[...x].map(([k,t])=>t.c.join('/')+':'+k).sort().join(' + ');
const digits=v=>v>0n?v.toString(2).length:1;
const LOG='log ';   // 'log n' is a letter for the number of digits of an input n, so that log log n can be said
const weight=m=>{if(m.weight===undefined){let s=0;for(const [n,[a,b,e]] of m)s+=n.startsWith(LOG)?b*.6:a*40+b*5+e*1e9;m.weight=s}return m.weight};
const heavy=x=>Math.max(-1e99,...[...x.values()].filter(t=>t.c[0]>0n).map(t=>weight(t.m)));
const grade=x=>[...x.values()].some(t=>t.c[0]<0n&&weight(t.m)>heavy(x))?-1e99:heavy(x);   // what falls in the end says nothing

/* ---- One family of inputs ----
   low gives the least value of a letter, or nothing if it may be negative. */
const answers=new Map(),line=x=>{if(x.line===undefined){let s='';for(const [k,t] of x)s+=t.c[0]+'/'+t.c[1]+':'+k+'+';x.line=s}return x.line};   // a sum never changes, and the order of its terms counts
class World{
 constructor(effort=40000){this.low=new Map();this.fixed=new Set();this.serial=0;this.left=effort;this.bits=new Map();this.open=new Map();this.choice=new Map();this.shares=new Map();this.bold=false}
 spend(n=1){if((this.left-=n)<0)quit('effort')}
 fresh(low){const n='?'+this.serial++;if(low!==undefined)this.low.set(n,low);return n}
 plain(m){for(const [n] of m)if(!this.low.has(n))return false;return true}   // all letters are 0 or more
 /* The least of x^a * log(x)^b * 2^(e*x) for x from low up, where it does not fall later. */
 gain(n,[a,b,e],some=false){
  let low=this.low.get(n);if(low===undefined)return 0;if(some&&low===0n)low=1n;
  if(a===0&&b===0&&e===0)return 1;
  if(low===0n&&(a<0||b<0||e<0))return 0;
  if(a>=0&&b>=0&&e>=0)return low===0n&&a>0?0:Math.pow(Number(low),a)*Math.pow(digits(low),b)*(e?Math.pow(2,Math.min(900,e*Number(low))):1);
  if(e<0||e===0&&(a<0||a===0&&b<0)||low>1n<<40n)return 0;
  const f=x=>Math.pow(x,a)*Math.pow(digits(BigInt(x)),b)*Math.pow(2,Math.min(900,e*x)),from=Number(low);let r=Infinity;
  for(let x=Math.max(from,1);x<from+600;x++)r=Math.min(r,f(x));
  // Past that, only the points where a digit is added count, and there it has to rise.
  const at=from+600;if(e){if(e*at*.69<Math.abs(a)+Math.abs(b)+1)return 0}else if(a*Math.log(at)<4*Math.abs(b))return 0;
  for(let k=1;k<50;k++)if(2**k>=from)r=Math.min(r,f(2**k));
  return r*(1-1e-9);
 }
 // Where a letter of the small one is 0, the small one is 0 and there is nothing to pay.
 ratio(big,small){let r=1;for(const [n,p] of divided(big,small))r*=this.gain(n,p,(small.get(n)?.[0]||0)>0);return r}
 /* A sum of positive terms that is not above x, or null. Each negative term is paid by a
    larger positive one. */
 settle(x){
  this.spend(1+(x.size>>2));
  const plus=[],minus=[];for(const t of x.values()){if(!this.plain(t.m))return null;(t.c[0]>0n?plus:minus).push({c:t.c,m:t.m})}
  if(!minus.length)return x;
  plus.sort((p,q)=>weight(q.m)-weight(p.m));minus.sort((p,q)=>weight(q.m)-weight(p.m));
  for(const t of minus){
   let need=qn(t.c);
   for(const p of plus){if(!need[0]||!p.c[0])continue;const r=this.half?this.halved(p.m,t.m):this.ratio(p.m,t.m);if(!(r>0))continue;
    const q=qdown(Math.min(r,2**100));if(!q[0])continue;const pays=qm(p.c,q);
    if(qc(pays,need)>=0){p.c=qa(p.c,qn(qd(need,q)));need=Z}else{need=qa(need,qn(pays));p.c=Z}
   }
   if(need[0])return null;
  }
  return poly(plus.filter(p=>p.c[0]).map(p=>[p.c,p.m]));
 }
 // The same where one length is at most half of another: P * P <= P * L / 2.
 halved(big,small){
  const [n,of]=this.half;let r=this.ratio(big,small);const a=small.get(n)?.[0]||0;
  for(let k=1;k<=a&&k<4;k++)r=Math.max(r,2**k*this.ratio(big,joined(joined(small,new Map([[n,[-k,0,0]]])),new Map([[of,[k,0,0]]]))));
  return r;
 }
 // Facts that can take the term t out of x, times what is missing.
 *uses(t,facts){
  for(const f of facts)for(const u of f.values()){
   if((u.c[0]>0n)!==(t.c[0]>0n))continue;
   let ok=true;for(const [n,q] of u.m){const p=t.m.get(n);if(!p||p[0]<q[0]||p[1]<q[1]||p[2]<q[2]){ok=false;break}}if(!ok)continue;
   const more=divided(t.m,u.m);for(const n of more.keys())if(!this.low.has(n)){ok=false;break}
   if(!u.m.size&&more.size)continue;
   if(ok)yield scale(more.size?mul(f,new Map([[key(more),{c:I,m:more}]])):f,qd(t.c,u.c));
  }
 }
 // Is x never negative, given the facts?
 // One hard question gets a part of the effort only, so that others can still be answered.
 prove(x,facts,depth=4){
  if(depth===4){
   const old=this.stop,left=this.left;this.stop=Math.max(old||0,left-700);
   // Another family asks much the same. With the full part of the effort, only what is written in key counts.
   let key=null;
   if(this.stop===left-700){
    key=line(x)+'|'+facts.map(line).join(';')+'|'+(this.half||'');for(const [n,v] of this.low)key+='|'+n+':'+v;
    const had=answers.get(key);if(had&&had.cost<=left){this.stop=old;this.left-=had.cost;return had.yes}
   }
   try{const yes=this.prove_(x,facts,4);if(key!==null){if(answers.size>20000)answers.clear();answers.set(key,{yes,cost:left-this.left})}return yes}finally{this.stop=old}
  }
  return this.prove_(x,facts,depth);
 }
 prove_(x,facts,depth){
  this.spend();if(this.settle(x))return true;if(!depth||this.left<this.stop)return false;
  const bad=[...x.values()].filter(t=>t.c[0]<0n||!this.plain(t.m)).sort((p,q)=>weight(q.m)-weight(p.m)).slice(0,3);
  if(depth===4){const top=[...x.values()].filter(t=>t.c[0]>0n&&t.m.size).sort((p,q)=>weight(q.m)-weight(p.m))[0];if(top)bad.push(top)}
  for(const t of bad)for(const f of this.uses(t,facts)){const y=sub(x,f);if(y.size<=x.size+3&&this.prove(y,facts,depth-1))return true}
  return false;
 }
 // The value of a sum of positive terms where every letter is as small as it can be.
 floor(x){return [...x.values()].every(u=>u.c[0]>0n&&[...u.m].every(([m,q])=>!q[1]&&!q[2]&&Number.isInteger(q[0])&&q[0]>=0&&this.low.get(m)>=0n))?[...x.values()].reduce((s,u)=>qa(s,qm(u.c,[[...u.m].reduce((r,[m,q])=>r*this.low.get(m)**BigInt(q[0]),1n),1n])),Z):null}
 // x >= 0 after a fact i * i <= n, where i is at least some number c: then c * i <= n.
 beyond(x,facts){
  for(const f of facts){const y=sub(x,f);let used=false;const z=poly(terms(y).map(([c,m])=>{const [[n,[a,b,e]]=[,[]]]=m;const low=this.low.get(n);if(c[0]>0n&&m.size===1&&a>1&&Number.isInteger(a)&&!b&&!e&&low>1n&&!terms(x).some(([,u])=>key(u)===key(m))){used=true;return [qm(c,Q(low**BigInt(a-1))),mono([[n,[1,0,0]]])]}return [c,m]}));if(used&&this.prove(z,facts))return true}
  return false;
 }
 positive(x,facts){return this.prove(sub(x,one),facts)}
 /* Something not above x that only has letters that are allowed, the largest one found. */
 under(x,facts,allowed,depth=5){
  let best=null;const seen=new Set(),logs=new Map();
  // How large it is where every letter is 2^30. One below a line may well stay small. A log that is taken off counts less where it is not of an input.
  const rank=y=>{let s=0;for(const t of y.values())s+=(t.c[0]<0n&&t.m.size===1&&[...t.m].some(([n,[a,b,e]])=>n[0]==='?'&&!a&&!e&&b===1)?.5:1)*qv(t.c)*Math.pow(2,Math.max(-900,Math.min(900,[...t.m].reduce((s,[,[a,b,e]])=>s+(a<0?a:a*30)+(b<0?b*.1:b*4.9)+(e<0?e:e*300),0))));return s};
  const go=(y,depth)=>{
   this.spend();const k=text(y);if(seen.has(k)||seen.size>120)return;seen.add(k);
   const t=[...y.values()].find(t=>{for(const n of t.m.keys())if(!allowed(n))return true;return false});
   if(!t){const r=rank(y);if(!best||r>best.r)best={r,y};return}
   // A log of a letter has at least the digits of what the letter is not below.
   const far=t.c[0]>0n&&[...t.m].find(([n,[a,b,e]])=>!allowed(n)&&!a&&!e&&b>0&&Number.isInteger(b)&&b<4);
   if(far&&depth>1&&this.plain(t.m)){
    const [n,[,b]]=far;let l=logs.get(n);if(l===undefined){logs.set(n,null);const y=this.under(atom(n),facts,allowed,2),z=y&&this.settle(y),v=z&&this.log(z);l=v&&this.settle(v)&&v||null;logs.set(n,l)}
    // x = a / m, rounded down: x + 1 is more than a / m, so x has at least log2(a) - log2(m) digits.
    const s=!l&&b===1&&this.shares.get(n),a_=s&&this.low.get(s.by)>=1n&&this.settle(s.of),v=a_&&this.log(a_);if(v)l=sub(v,atom(s.by,[0,1,0]));
    if(l){let r=poly([[t.c,mono([...t.m].filter(([k])=>k!==n))]]);for(let i=0;i<b;i++)r=mul(r,l);go(add(sub(y,new Map([[key(t.m),t]])),r),depth-1)}
   }
   if(t.c[0]>0n&&this.plain(t.m))go(sub(y,new Map([[key(t.m),t]])),depth);
   // c * i^p >= B, so i >= (B / c)^(1/p): how far a loop got that ends at a root.
   if(depth&&t.c[0]>0n&&t.m.size===1){
    const [[n,[a,b,e]]]=t.m;
    if(a===1&&!b&&!e&&this.low.get(n)>=0n)for(const f of facts){
     const u=f.size<=3&&[...f.values()].filter(u=>u.m.has(n));if(!u||u.length!==1||u[0].c[0]<=0n||u[0].m.size!==1)continue;const [p,q,r]=u[0].m.get(n);if(!(p>=2)||!Number.isInteger(p)||q||r)continue;
     const B=this.settle(neg(sub(f,new Map([[key(u[0].m),u[0]]]))));if(B&&B.size)go(add(sub(y,new Map([[key(t.m),t]])),scale(this.power(scale(B,qd(I,u[0].c)),1/p),t.c)),depth-1);
    }
   }
   // i * j >= B and i >= 1, so j >= B / i.
   if(depth&&t.c[0]>0n&&t.m.size===1){
    const [[n,[a,b,e]]]=t.m;
    if(a===1&&!b&&!e)for(const f of facts){
     const u=f.size<=3&&[...f.values()].filter(u=>u.m.has(n));if(!u||u.length!==1||u[0].c[0]<=0n||u[0].m.size!==2||f.size<2)continue;
     const [i,p]=[...u[0].m].find(([k])=>k!==n),q=u[0].m.get(n);if(!allowed(i)||!(this.low.get(i)>=1n)||p[0]!==1||p[1]||p[2]||q[0]!==1||q[1]||q[2])continue;
     go(sub(y,mul(f,poly([[qd(t.c,u[0].c),mono([[i,[-1,0,0]]])]]))),depth-1);
    }
   }
   if(depth)for(const f of this.uses(t,facts)){const z=sub(y,f);if(z.size<=y.size+3)go(z,depth-1)}
  };
  go(x,depth);return best?.y??null;
 }
 above(x,facts,allowed,depth){const r=this.under(neg(x),facts,allowed,depth);return r&&neg(r)}
 // Not above either of the two, for sums of positive terms.
 lesser(x,y){
  if(same(x,y))return x;
  if(this.settle(sub(y,x)))return x;if(this.settle(sub(x,y)))return y;
  const out=[];for(const [k,t] of x){const u=y.get(k);if(u)out.push([qc(t.c,u.c)<0?t.c:u.c,t.m])}
  // A term of one that beats a term of the other counts as much as that other term.
  for(const [p,q] of [[x,y],[y,x]])for(const [k,t] of p)if(!q.has(k)&&t.c[0]>0n){const u=[...q.values()].find(u=>u.c[0]>0n&&!p.has(key(u.m))&&this.ratio(u.m,t.m)>0);if(u){const r=qdown(Math.min(1e9,this.ratio(u.m,t.m)));const c=qm(u.c,r);out.push([qc(t.c,c)<0?qm(t.c,Q(1n,4n)):qm(c,Q(1n,4n)),t.m])}}
  return poly(out);
 }
 // A sum of positive terms to a power, at least.
 power(x,p){
  if(p===1)return x;
  if(Number.isInteger(p)&&p<=6){let y=one;for(let i=0;i<p;i++)y=mul(y,x);return y}
  const t=[...x.values()].sort((p,q)=>weight(q.m)-weight(p.m))[0];if(!t)return zero;
  return poly([[qdown(Math.pow(qv(t.c),p)),mono([...t.m].map(([n,q])=>[n,q.map(v=>v*p)]))]]);
 }
 // At least log2 of a sum of positive terms.
 log(x){
  const t=[...x.values()].sort((p,q)=>weight(q.m)-weight(p.m))[0];if(!t)return null;
  const c=Math.log2(qv(t.c));if(!Number.isFinite(c))return null;
  const out=[[Q(BigInt(Math.floor(c*1024)),1024n),none]];
  for(const [n,[a,b,e]] of t.m){
   if(a<0||b<0)return null;
   if(a){const q=qdown(a);out.push([q,mono([[n,[0,1,0]]])],[qn(q),none])}   // digits(x) - 1 <= log2(x)
   if(e)out.push([e>0?qdown(e):qn(qa(qdown(-e),Q(1n,1n<<30n))),mono([[n,[1,0,0]]])]);
  }
  return poly(out);
 }
}
const con_=v=>[v,1n];
const strict=p=>add(p,con(-1n));
/* The sum of c * t^a * ... for t from 0 to N - 1, where N >= T, and N < T + 1 if exact. */
function series(W,x,t,T,exact){
 const parts=[];const less=strict(T);
 for(const [c,m] of terms(x)){
  const p=m.get(t)||[0,0,0],rest=poly([[c,mono([...m].filter(([n])=>n!==t))]]),inv=[...m.keys()].find(n=>n.startsWith(t+'+'));
  if(inv){
   if(c[0]<0n||p[0]||p[1]||p[2]||m.get(inv)[0]!==1)return null;
   const r=BigInt(inv.slice(t.length+1)),l=W.settle(T)&&W.log(W.settle(T));if(!l)return null;
   const s=W.settle(add(l,con(-BigInt(digits(r)))));if(!s)return null;   // ln(N/r) >= 0.69 * log2(N/r)
   parts.push(mul(poly([[c,mono([...m].filter(([n])=>n!==t&&n!==inv))]]),scale(s,Q(69n,100n))));continue;
  }
  const [a,b,e]=p;
  if(!a&&!b&&!e){if(c[0]>0n)parts.push(mul(rest,T));else if(exact)parts.push(mul(rest,add(T,one)));else return null;continue}
  if(c[0]<0n){if(!exact||b||e||a<0||!Number.isInteger(a))return null;parts.push(scale(mul(rest,W.power(add(T,one),a+1)),Q(1n,BigInt(a+1))));continue}
  if(e<0||a<0||b<0)return null;
  if(e){   // the last trip alone
   let s=rest;for(const [d,k] of terms(less)){if(!k.size){const v=e*qv(d);s=scale(s,qdown(Math.pow(2,v)));continue}const [[n,q]]=k;if(k.size>1||q[0]!==1||q[1]||q[2])return null;s=mul(s,atom(n,[0,0,e*qv(d)]))}
   parts.push(s);continue;
  }
  const base=W.settle(less);
  // Perhaps there is no trip at all. T^(a+1)/(a+1) - T^a is right for that as well.
  if(!base){if(b||!Number.isInteger(a)||!W.settle(T))return null;parts.push(mul(rest,sub(scale(W.power(T,a+1),Q(1n,BigInt(a+1))),W.power(T,a))));continue}
  if(!b){parts.push(scale(mul(rest,W.power(Number.isInteger(a)?less:base,a+1)),qdown(1/(a+1))));continue}
  // Half of the trips have at least half of the last t.
  const l=W.log(base);if(!l||!Number.isInteger(b))return null;let s=mul(rest,scale(mul(T,W.power(base,a)),qdown(Math.pow(.5,a+1))));
  for(let i=0;i<b;i++)s=mul(s,add(l,con(-1n)));parts.push(s);
 }
 return add(zero,...parts);
}
// The sum of a polynomial in s for s from 0 to t - 1, as a polynomial in t.
function total(x,t){
 const out=[];
 for(const [c,m] of terms(x)){
  const [a,b,e]=m.get(t)||[0,0,0],rest=poly([[c,mono([...m].filter(([n])=>n!==t))]]),T=atom(t);if(b||a&&e)return null;
  // 1 + 2 + 4 + ..., and 1 + 1/2 + 1/4 + ...
  if(e){if(!Number.isInteger(e)||Math.abs(e)>8)return null;const k=e>0?[1n<<BigInt(e),1n]:[1n,1n<<BigInt(-e)];out.push(scale(mul(rest,sub(atom(t,[0,0,e]),one)),qd(I,qa(k,[-1n,1n]))));continue}
  const f={0:()=>T,1:()=>scale(mul(T,strict(T)),Q(1n,2n)),2:()=>scale(mul(mul(T,strict(T)),add(T,strict(T))),Q(1n,6n))}[a];if(!f)return null;
  out.push(mul(rest,f()));
 }
 return add(zero,...out);
}
const swap=(x,n,y)=>{const out=[];for(const [c,m] of terms(x)){const p=m.get(n);if(m.has(LOG+n))return null;if(!p){out.push(poly([[c,m]]));continue}if(p[1]||p[2]||p[0]<0||!Number.isInteger(p[0]))return null;let r=poly([[c,mono([...m].filter(([k])=>k!==n))]]);for(let i=0;i<p[0];i++)r=mul(r,y);out.push(r)}return add(zero,...out)};
const inverse={'<':'>=','<=':'>','>':'<=','>=':'<','==':'!=','!=':'=='};
const kids=s=>[s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)].filter(Array.isArray);
function writes(body,out=new Set()){for(const s of body){if(['set','put'].includes(s.k))out.add(s.name);for(const i of s.e?.changes||[])out.add(s.e.args[i].name);kids(s).forEach(b=>writes(b,out))}return out}
const every=(x,f)=>{if(Array.isArray(x))x.forEach(y=>every(y,f));else if(x&&typeof x==='object'&&!(x instanceof Map)){f(x);for(const y of Object.values(x))if(y&&typeof y==='object')every(y,f)}};

/* ---- One function for one family ---- */
function follow(W,fn,find,start,facts0,how={}){
 const stack=[];
 const fork=p=>({...p,env:new Map(p.env),facts:p.facts.slice(),calls:p.calls.slice(),wave:p.wave.slice()});
 const pay=(p,x)=>{p.cost=add(p.cost,x)};
 const know=(p,x)=>{const c=constant(x);if(c)return;p.facts.push(x);for(const w of p.when||[])if(same(x,w.no))p.facts.push(strict(w.d))};
 const letter=(p,low,...facts)=>{const n=W.fresh(low),a=atom(n);for(const f of facts)know(p,f(a));return a};
 /* Words of a number, at least. A word has at most 64 * log(input) bits. */
 const wide=()=>poly([[Q(1n,64n),mono(W.sizes.map(n=>[n,[0,-1,0]]))]]);
 function long(v,p){
  if(!v||Array.isArray(v))return one;
  let best=null;
  for(const t of v.values()){
   if(t.c[0]<=0n)continue;let b=zero,big=false;
   for(const [n,[a,,e]] of t.m){if(e>0){b=add(b,scale(atom(n),qdown(e)));big=true}const w=W.bits.get(n);if(w&&a>=1){b=add(b,w);big=true}}
   if(big&&(!best||heavy(b)>heavy(best)))best=b;
  }
  if(!best)return one;
  // The other terms only add to it.
  for(const t of v.values())if(t.c[0]<0n||!W.plain(t.m))return one;
  const c=mul(best,wide());return heavy(c)>0?c:one;
 }
 const store=(p,v)=>{const w=long(v,p);pay(p,w);p.mem=heavier(p.mem,w)};
 const heavier=(a,b)=>heavy(b)>heavy(a)?b:a;
 function expr(e,p){
  switch(e.k){
   case 'num':return con(BigInt(e.v));
   case 'known':return typeof e.value==='bigint'?con(e.value):letter(p);
   case 'name':{const v=p.env.get(e.name);return v instanceof Map||Array.isArray(v)?v:letter(p)}
   case 'any':return letter(p);
   case 'index':{const i=expr(e.index,p);pay(p,one);const a=p.env.get(e.name);return element(a,i,p)}
   case 'logic':{expr(e.a,p);return letter(p,0n,a=>sub(one,a))}
   case 'record':return e.args.map(a=>expr(a,p));
   case 'binary':return binary(e,p);
   case 'call':return call(e,p);
  }
  quit('form');
 }
 const element=(a,i,p)=>{
  if(a?.like==='zeros')return zero;if(a?.like==='ones')return one;
  if(a?.like==='last'){   // 0, and 1 at the end: the value says where it is
   const d=sub(a.len,add(i,one));if(W.prove(strict(d),p.facts))return zero;if(W.prove(neg(d),p.facts))return one;
   const v=letter(p,0n,x=>sub(one,x));p.when=[...p.when||[],{no:neg(v),of:v,d}];return v;
  }
  if(a?.like==='large')return atom('largest('+a.input+')');if(a?.like==='rising')return i;if(a?.like==='falling')return sub(a.len,i);
  const lo=a?.cells?.[0],hi=a?.cells?.[1],k=a?.input?'in '+a.input+' '+text(i):null,old=k&&p.reads?.get(k);if(old)return old;
  const v=letter(p,lo!=null&&lo>=0n?lo:undefined,...lo!=null&&lo<0n?[x=>add(x,con(-lo))]:[],...hi!=null?[x=>sub(con(hi),x)]:[]);
  if(k)p.reads=new Map(p.reads||[]).set(k,v);return v;
 };
 function binary(e,p){
  if(e.op==='??')quit('form');
  const a=expr(e.a,p),b=expr(e.b,p);if(Array.isArray(a)||Array.isArray(b))quit('form');
  if(inverse[e.op]){pay(p,one);const d=decide(e.op,a,b,p);return d===null?letter(p,0n,x=>sub(one,x)):con(d?1n:0n)}
  if(e.op==='*'){pay(p,mul(long(a,p),long(b,p)));return mul(a,b)}
  if(e.op==='+'||e.op==='-'){const v=e.op==='+'?add(a,b):sub(a,b),x=long(a,p),y=long(b,p);pay(p,heavier(heavier(x,y),long(v,p)));return v}
  pay(p,heavier(long(a,p),long(b,p)));
  return parts(e.op,a,b,p);
 }
 // The quotient and the remainder have letters of their own. Equal ones get the same letter.
 function parts(op,a,b,p){
  if(W.chain){know(p,sub(a,b));know(p,strict(sub(scale(b,[2n,1n]),a)));know(p,strict(b));return op==='/'?one:sub(a,b)}
  const k=constant(b),c=constant(a),whole_=divided(op,a,b,k,p);if(whole_)return whole_;
  if(k&&c&&k[1]===1n&&c[1]===1n&&k[0])return con(op==='/'?c[0]/k[0]:c[0]%k[0]);
  const id=op+' '+text(a)+' by '+text(b),old=p.reads?.get(id);if(old)return old;
  const [d0]=b.size===1?b.values():[],share=x=>{if(op==='/'&&d0&&d0.m.size===1&&d0.c[0]===1n&&d0.c[1]===1n)for(const n of names(x))if(n[0]==='?'){const [m,q]=[...d0.m][0];if(q[0]===1&&!q[1]&&!q[2])W.shares.set(n,{of:a,by:m})}return x};
  // The compiler has proved that no divisor is zero.
  if(!k&&!W.positive(b,p.facts)&&W.prove(b,p.facts))know(p,strict(b));
  const nonneg=W.prove(a,p.facts),positive_=k?k[0]>0n:W.positive(b,p.facts),keep=x=>{share(x);p.reads=new Map(p.reads||[]).set(id,x);if([a,b].every(y=>[...names(y)].every(n=>W.fixed.has(n))))for(const n of names(x))if(n[0]==='?')W.fixed.add(n);return x};
  if(op==='/'){
   if(k&&k[0]>1n)return keep(nonneg?letter(p,(v=>v?v[0]/(v[1]*k[0]):0n)(W.floor(a)),x=>sub(a,scale(x,k)),x=>sub(add(scale(x,k),con(k[0]-1n)),a)):letter(p,undefined,x=>add(sub(a,scale(x,k)),con(k[0]-1n)),x=>sub(add(scale(x,k),con(k[0]-1n)),a)));
   if(nonneg&&positive_){
    const [u]=b.values(),turned=b.size===1&&poly([[qd(I,u.c),over(u.m)]]);
    return keep(letter(p,0n,x=>sub(a,x),x=>sub(a,mul(x,b)),...turned?[x=>sub(add(x,one),mul(a,turned)),x=>sub(mul(a,turned),x)]:[]));
   }
   return keep(letter(p));
  }
  if(!positive_)return keep(letter(p));
  if(!nonneg)return keep(letter(p,undefined,x=>add(x,strict(b)),x=>sub(strict(b),x)));
  const r=letter(p,0n,x=>sub(strict(b),x),x=>sub(a,x));
  // A number that is prime has no divisor between 2 and itself.
  if(W.prime&&same(a,atom(W.prime))&&W.prove(add(b,con(-2n)),p.facts)&&(W.positive(sub(a,b),p.facts)||W.beyond(strict(sub(a,b)),p.facts)))know(p,strict(r));
  return keep(r);
 }
 /* a = Q*b + R as polynomials with whole factors, where R stays below b. In a family where a
    letter H is a multiple of every number up to some size, its terms leave no remainder. */
 const wholly=x=>[...x.values()].every(u=>u.c[1]===1n&&[...u.m.values()].every(q=>!q[1]&&!q[2]&&q[0]>0&&Number.isInteger(q[0])));
 function divided(op,a,b,k,p){
  if(k&&(k[1]!==1n||k[0]<=0n)||constant(a)||!b.size||!wholly(a)||!wholly(b))return null;
  let R=a;const H=W.apex;
  if(H&&op==='%'&&[...a.values()].some(u=>u.m.has(H.of))&&W.prove(sub(H.to,b),p.facts))R=poly(terms(a).filter(([,m])=>!m.has(H.of)));
  let left=R,Q_=zero,rest=zero;const top=[...b.values()].sort((x,y)=>weight(y.m)-weight(x.m))[0];
  for(let i=0;left.size;i++){
   if(i>24)return null;const u=[...left.values()].sort((x,y)=>weight(y.m)-weight(x.m))[0],one_=poly([[u.c,u.m]]),m=joined(u.m,over(top.m));
   // A constant divisor takes what it can from the constant, and has to divide the other factors.
   const c=k&&!u.m.size?((v,d)=>v>=0n?v/d:-((-v+d-1n)/d))(u.c[0],k[0]):u.c[0]%top.c[0]===0n&&[...m.values()].every(q=>q[0]>0)?u.c[0]/top.c[0]:null;
   if(!c){rest=add(rest,one_);left=sub(left,one_);continue}
   const y=poly([[[c,1n],m]]);Q_=add(Q_,y);left=sub(left,mul(y,b));
  }
  if(!Q_.size&&R===a)return null;
  if(!(k||W.positive(b,p.facts))||!W.prove(a,p.facts)||!W.prove(rest,p.facts)||!W.prove(strict(sub(b,rest)),p.facts))return null;
  return op==='/'?Q_:rest;
 }
 const decide=(op,a,b,p)=>{
  const d=sub(b,a),at=x=>W.prove(x,p.facts,op==='=='&&d.size>2?2:4);
  switch(op){
   case '<':return at(strict(d))?true:at(neg(d))?false:null;
   case '<=':return at(d)?true:at(strict(neg(d)))?false:null;
   case '>':return decide('<',b,a,p);case '>=':return decide('<=',b,a,p);
   case '==':return !d.size?true:at(strict(d))||at(strict(neg(d)))?false:null;
   case '!=':{const r=decide('==',a,b,p);return r===null?null:!r}
  }
 };
 const assume=(op,a,b,p)=>{
  const d=sub(b,a);
  switch(op){
   case '<':know(p,strict(d));break;case '<=':know(p,(p.apart||[]).some(x=>same(x,d)||same(x,neg(d)))?strict(d):d);break;case '>':know(p,strict(neg(d)));break;case '>=':know(p,(p.apart||[]).some(x=>same(x,d)||same(x,neg(d)))?strict(neg(d)):neg(d));break;
   case '==':know(p,d);know(p,neg(d));break;
   case '!=':if(W.prove(d,p.facts,d.size>2?2:4))know(p,strict(d));else if(W.prove(neg(d),p.facts,d.size>2?2:4))know(p,strict(neg(d)));else p.apart=[...p.apart||[],d];
  }
  return p;
 };
 // What a test can say: [path, true or false] for each way.
 function test(e,p){
  if(e.k==='logic'){const out=[];for(const [q,y] of test(e.a,p))if(y!==(e.op==='and'))out.push([q,y]);else out.push(...test(e.b,q));return out}
  let op='!=',a,b;
  if(e.k==='binary'&&inverse[e.op]){a=expr(e.a,p);b=expr(e.b,p);op=e.op;if(Array.isArray(a)||Array.isArray(b))quit('form');pay(p,heavier(long(a,p),long(b,p)))}else{a=expr(e,p);b=zero;if(Array.isArray(a))quit('form')}
  const d=decide(op,a,b,p);if(d!==null)return [[p,d]];
  const both=sub(a,b),ways=[assume(op,a,b,fork(p)),assume(inverse[op],a,b,fork(p))];
  // The inputs decide this, so the family can.
  if(how.choices&&[...names(both)].every(n=>W.fixed.has(n))){const id=(e.line||0)+' '+op+' '+text(both),c=W.choice.get(id);if(c!==undefined)return [[ways[c?0:1],c]];W.open.set(id,e)}
  // Is it true in every k-th trip?
  if(how.upper&&stack.length===1&&'!='.includes(op[0])&&e.k==='binary'&&e.a.k==='binary'&&e.a.op==='%'&&e.a.b.k==='num'&&e.b.k==='num'&&BigInt(e.a.b.v)>1n){const x=expr(e.a.a,fork(p));ways.forEach((q,i)=>q.beats=[...q.beats||[],{e,k:BigInt(e.a.b.v),c:BigInt(e.b.v),x,hit:i===(op==='=='?0:1)}])}
  const w=rhythm(e,p,op);if(w)ways.forEach((q,i)=>q.wave.push({...w,hit:i===(op==='=='?0:1)}));
  return [[ways[0],true],[ways[1],false]];
 }
 function rhythm(e,p,op){
  const top=stack.at(-1);if(!top||e.k!=='binary'||!['==','!='].includes(op)||e.a.k!=='binary'||e.a.op!=='%'||e.b.k!=='num')return null;
  const q=fork(p),k=constant(expr(e.a.b,q)),x=expr(e.a.a,q),c=BigInt(e.b.v);if(!k||k[0]<2n||k[1]!==1n||c<0n||c>=k[0]||k[0]>1n<<40n||!W.prove(x,p.facts))return null;
  let y=x;for(const [n,v] of top.exact||[]){y=swap(y,n,v);if(!y)return null}
  const t=y.get(key(atom(top.t).values().next().value.m)),rest=t&&sub(y,scale(atom(top.t),t.c));if(!t||t.c[1]!==1n||gcd(t.c[0],k[0])!==1n||names(rest).size||constant(rest)[1]!==1n)return null;
  return {k:k[0],t:top.t};
 }
 // An argument: a number, or an array with its length.
 function given(a,p){
  const v=['name','part'].includes(a.k)&&p.env.get(a.name);if(!v||!v.len)return expr(a,p);
  return a.k==='part'?{...v,len:expr({k:'name',name:a.top},p),input:null}:v;
 }
 function call(e,p){
  if(e.name==='error')quit('form');
  if(e.name==='len'){pay(p,one);return p.env.get(e.args[0].name)?.len||letter(p,0n)}
  const own=e.name===fn.name,g=find(e.name);
  const xs=e.args.map(a=>given(a,p));pay(p,one);
  // Nothing is known about the elements of an array after a call that changes it.
  const after=r=>{for(const i of e.changes||[]){const n=e.args[i].name,a=p.env.get(n);if(a?.len)p.env.set(n,{len:a.len,cells:a.cells})}if(e.changes)p.reads=null;return r};
  if(own)return after(again(e,xs,p));
  if(g)return after(inside(g,xs,p));
  if(e.name==='min'||e.name==='max'){
   const [a,b]=xs,up=e.name==='max';pay(p,one);if(Array.isArray(a)||Array.isArray(b))quit('form');
   if(W.prove(sub(a,b),p.facts))return up?a:b;if(W.prove(sub(b,a),p.facts))return up?b:a;
   const pos=W.prove(a,p.facts)&&W.prove(b,p.facts);
   return letter(p,pos?0n:undefined,...up?[x=>sub(x,a),x=>sub(x,b),...pos?[x=>sub(add(a,b),x)]:[]]:[x=>sub(a,x),x=>sub(b,x)]);
  }
  return letter(p);
 }
 function again(e,xs,p){
  const r=how.result?.(xs,p)??letter(p,how.sign);p.calls.push({e,xs,r});return r;
 }
 // The body of another function takes the place of its call.
 function inside(g,xs,p){
  if(stack.length>12)quit('depth');
  let self=false;every(g.body,x=>{if(x.k==='call'&&x.name===g.name||x.k==='recur')self=true});
  if(self){
   if(xs.some(x=>!(x instanceof Map)))return letter(p);
   const l=Known.linked(g);if(l)p.chains=[...p.chains||[],{of:g,xs:[xs[l.x],xs[l.y]],each:Q(3n)}];
   const r=recursion(W,g,find,xs,p.facts);if(!r)return g.fields?g.fields.map(()=>letter(p)):letter(p);
   pay(p,r.time);p.mem=heavier(p.mem,r.space);return r.result?letter(p,0n,x=>sub(x,r.result)):letter(p);
  }
  const f=follow(W,g,find,null,null,{});
  const q=fork(p);q.env=new Map(g.params.map((x,i)=>[x.name,xs[i]?.len?{...xs[i],input:null}:xs[i]]));q.cost=zero;q.reads=null;
  const outs=f.run(q);if(!outs.length)quit('no end');
  let cost=outs[0].cost;for(const o of outs.slice(1))cost=lowest(cost,o.cost,o.facts);
  for(const o of outs)p.mem=heavier(p.mem,o.mem);
  const links=outs[0].chains?.filter(h=>outs.every(o=>o.chains?.some(g=>g.of===h.of&&g.xs.every((y,j)=>same(y,h.xs[j])))));if(links?.length)p.chains=links;
  pay(p,cost);if(outs.length===1){p.facts=outs[0].facts;return outs[0].value}
  return g.fields?g.fields.map(()=>letter(p)):letter(p);
 }
 // Costs of two paths: letters that are not in both are taken out first.
 function lowest(x,y,facts){const ok=n=>!/^\?/.test(n);const a=W.under(x,facts,ok)||one,b=W.under(y,facts,ok)||one;return W.lesser(W.settle(a)||zero,W.settle(b)||zero)}
 function merge(ps){
  if(ps.length<=8)return ps;
  const [first,...rest]=ps,out=fork(first);out.wave=[];
  for(const [n,v] of first.env){if(rest.every(q=>{const w=q.env.get(n);return w===v||v instanceof Map&&w instanceof Map&&same(v,w)}))continue;out.env.set(n,v?.len?{...v,like:null,input:null}:Array.isArray(v)?v.map(()=>letter(out)):letter(out))}
  const keys=rest.map(q=>new Set(q.facts.map(text)));out.facts=first.facts.filter(f=>keys.every(k=>k.has(text(f))));out.reads=null;
  out.cost=ps.map(q=>[q.cost,q.facts]).reduce(([x,f],[y,g])=>[lowest(x,y,[...f,...g].filter((_,i)=>i<f.length)),f])[0];
  if(ps.some(q=>q.calls.length!==first.calls.length))quit('calls');
  return [out];
 }
 // Follow statements. The result is the paths that go on. Paths that end go to outs.
 function block(stmts,ps,outs){
  for(const s of stmts){
   const next=[];
   for(const p of ps){W.spend();next.push(...step(s,p,outs))}
   ps=merge(next);if(!ps.length)break;
  }
  return ps;
 }
 const scoped=(ps,p)=>{for(const q of ps)for(const n of [...q.env.keys()])if(!p.env.has(n))q.env.delete(n);return ps};
 function step(s,p,outs){
  switch(s.k){
   case 'let':case 'var':case 'set':{const v=expr(s.e,p);store(p,v);p.env.set(s.name,v);return [p]}
   case 'unpack':{const v=expr(s.e,p);pay(p,one);s.names.forEach((n,i)=>{pay(p,one);p.env.set(n,Array.isArray(v)?v[i]:letter(p))});return [p]}
   case 'array':{const v=expr(s.e,p),c=con(BigInt(s.exact));pay(p,s.blank?one:c);p.mem=heavier(p.mem,c);p.env.set(s.name,{len:c,cells:s.cells?.domain});return [p]}
   case 'put':{expr(s.e,p);expr(s.index,p);pay(p,one);const a=p.env.get(s.name);p.env.set(s.name,{len:a.len,cells:a.cells});return [p]}
   case 'print':{if(s.e){const w=long(expr(s.e,p),p);pay(p,mul(w,w))}pay(p,one);return [p]}
   case 'assert':{pay(p,one);return test(s.e,p).filter(x=>x[1]).map(x=>x[0])}
   case 'return':case 'recur':{
    pay(p,one);const tail=s.k==='recur'||s.e.k==='call'&&s.e.name===fn.name;
    if(tail){const xs=s.e.args.map(a=>given(a,p));p.value=again(s.e,xs,p);p.calls.at(-1).tail=true}else p.value=expr(s.e,p);
    outs.push(p);return [];
   }
   case 'if':{pay(p,one);const out=[];for(const [q,y] of test(s.e,p))out.push(...scoped(block(y?s.yes:s.no,[q],outs),p));return out}
   case 'while':case 'for':case 'forever':if(s.parallel)quit('parallel');return loop(s,p,outs);
  }
  quit('form');
 }
 /* Tests as a list of ways to stay in the loop. In each, m >= 1 as long as it goes on. */
 function measures(e,p){
  if(e.k==='logic'){const a=measures(e.a,p),b=measures(e.b,p);return a&&b&&{all:e.op==='and',of:[a,b]}}
  if(e.k!=='binary'||!inverse[e.op]){return null}
  const q=fork(p),a=expr(e.a,q),b=expr(e.b,q);if(Array.isArray(a)||Array.isArray(b))return null;const d=sub(b,a);
  // Before a prime, there is nothing from 2 up that divides it.
  if(W.prime&&e.op==='!='&&same(b,zero)&&e.a.k==='binary'&&e.a.op==='%'){const x=expr(e.a.a,q),y=expr(e.a.b,q);if(same(x,atom(W.prime))&&W.prove(add(y,con(-2n)),q.facts))return {m:[sub(x,y)]}}
  // 0 < i < j, so i % j is i and not 0.
  if(!how.upper&&e.op==='!='&&same(b,zero)&&e.a.k==='binary'&&e.a.op==='%'){const x=expr(e.a.a,q),y=expr(e.a.b,q);if(x instanceof Map&&y instanceof Map&&W.prove(add(x,con(-1n)),q.facts))return {m:[sub(y,x)]}}
  const w=e.op==='=='&&(q.when||[]).find(w=>same(d,w.of)||same(neg(d),w.of));if(w)return {m:[w.d]};   // 0 == 0 before the end
  return {m:{'<':[d],'<=':[add(d,one)],'>':[neg(d)],'>=':[add(neg(d),one)],'!=':[d,neg(d)],'==':[]}[e.op],apart:e.op==='!='};
 }
 function loop(s,p,outs){
  if(stack.length>5)quit('depth');
  // Quotients in the test that no trip changes get their letters first.
  if(s.k==='while'){const w=writes(s.body),c=p.cost;every(s.e,e=>{if(e.k==='binary'&&'/%'.includes(e.op)){let ok=true;every(e,x=>{if(x.k==='name'&&w.has(x.name)||['index','call','prop'].includes(x.k))ok=false});if(ok)expr(e,p)}});p.cost=c}
  const before=p.env,t='@'+W.serial++;W.low.set(t,0n);
  const written=[...writes(s.body)].filter(n=>before.has(n));let nums=written.filter(n=>before.get(n) instanceof Map);const marks=new Map(nums.map(n=>[n,W.fresh()]));
  // A number that is set only under some test may never be set for this family. That is a guess, and each trip has to keep it.
  const kept=new Set(stack.length<2&&!how.upper?nums.filter(n=>!s.body.some(x=>x.k==='set'&&x.name===n)):[]);
  if(written.some(n=>Array.isArray(before.get(n))))quit('form');
  const list=s.k==='for'&&s.from?before.get(s.from):null,fixed=s.k==='for'?list?list.len:con(BigInt(s.count)):null;
  const invariant=n=>!marks_.has(n)&&!later(n),marks_=new Set(marks.values()),since=W.serial,later=n=>n[0]==='?'&&Number(n.slice(1))>=since;
  // The least value at the start, kept as long as every trip keeps it.
  for(const n of nums){const x=before.get(n),c=W.under(x,p.facts,()=>false);let v=c&&constant(c);const far=W.floor(x);if(far&&(!v||qc(far,v)>0))v=far;if(v&&v[0]>=0n)W.low.set(marks.get(n),v[0]/v[1])}
  // What never falls stays above where it began, and what never rises stays below.
  const caps=new Map(),tides=new Map(),top={t,exact:null},learned=new Set();let shape=null,ends=null,quits=null,entered=true;
  const head=()=>{
   const q=fork(p);q.cost=zero;q.calls=[];q.wave=[];q.mem=zero;
   for(const n of nums)q.env.set(n,kept.has(n)?before.get(n):atom(marks.get(n)));
   for(const n of written)if(!marks.has(n)){const a=before.get(n);q.env.set(n,{len:a.len,cells:a.cells})}
   if(W.prime&&W.prime===marks.get(nums.find(n=>marks.get(n)===W.prime)))know(q,add(atom(W.prime),con(-5n)));
   if(shape)for(const n of nums){const {lo,hi}=shape.get(n),x=atom(marks.get(n));for(const f of [lo&&sub(x,lo),hi&&sub(hi,x)])if(f){know(q,f);learned.add(f)}}
   // Inputs built backwards are checked against the tests alone. All this follows from them.
   if(!W.chain)for(const c of caps.values())know(q,c);
   if(!W.chain)for(const [n,[up,down]] of tides){const d=sub(atom(marks.get(n)),before.get(n));for(const f of [up&&d,down&&neg(d)])if(f){know(q,f);learned.add(f)}}
   if(fixed)know(q,strict(sub(fixed,atom(t))));
   return q;
  };
  const trip=()=>{
   ends=[];quits=[];stack.push(top);
   try{
    let starts=[head()];
    if(s.k==='while')starts=test(s.e,starts[0]).filter(x=>x[1]).map(x=>x[0]);
    entered=starts.length>0;
    if(s.k==='for')for(const q of starts){pay(q,one);q.env.set(s.name,list?element(list,atom(t),q):add(atom(t),con(BigInt(s.start))))}
    ends=scoped(block(s.body,starts,quits),p);
   }finally{stack.pop()}
  };
  for(let round=0;;round++){
   trip();let ok=true;
   for(const n of kept)if(!ends.every(q=>{const v=q.env.get(n);return v instanceof Map&&same(v,before.get(n))})){kept.delete(n);ok=false}
   if(!ok){round--;continue}
   for(const n of nums)if(!kept.has(n)){const x=marks.get(n),low=W.low.get(x);if(low!==undefined&&!ends.every(q=>W.prove(sub(q.env.get(n),con(low)),q.facts))){const next=low>1n?1n:low===1n?0n:null;if(next===null)W.low.delete(x);else W.low.set(x,next);ok=false}}
   if(ok)break;if(round>6)quit('rounds');
  }
  nums=nums.filter(n=>!kept.has(n));for(const n of kept)marks_.delete(marks.get(n));
  // No state lets a trip begin, so the loop is only its test.
  if(!entered){pay(p,one);return test(s.e,p).filter(x=>!x[1]).map(x=>x[0])}
  // How each number moves: x' >= a*x + d in every trip, or x' <= a*x + d.
  const line=(y,q,x,side)=>{
   const ok=n=>n===x||!marks_.has(n)&&!later(n),r=side>0?W.under(y,q.facts,ok):W.above(y,q.facts,ok);if(!r)return null;
   let a=Z,d=[];for(const [c,m] of terms(r)){if(!m.has(x)){d.push([c,m]);continue}if(m.get(x)[0]<0&&(c[0]>0n)===(side>0)&&W.plain(m))continue;if(m.size>1||m.get(x)[0]!==1||m.get(x)[1]||m.get(x)[2])return {by:r};a=c}
   return {a,d:poly(d)};
  };
  const worst=(list,side,x)=>{   // one rule for all paths
   if(!list.length||list.some(r=>!r||r.by))return null;
   if(list.every(r=>qc(r.a,list[0].a)===0)){let d=list[0].d;for(const r of list){if(W.settle(side>0?sub(r.d,d):sub(d,r.d)))continue;if(W.settle(side>0?sub(d,r.d):sub(r.d,d)))d=r.d;else return null}return {a:list[0].a,d}}
   if(W.low.get(x)===undefined)return null;
   const a=list.map(r=>r.a).reduce((u,v)=>(qc(u,v)<0)===(side>0)?u:v);if(a[0]<=0n)return null;return worst(list.map(r=>({a,d:r.d})),side,x);
  };
  const moves=(value,x,start)=>{
   const lo=worst(ends.map(q=>line(value(q),q,x,1)),1,x),hi=worst(ends.map(q=>line(value(q),q,x,-1)),-1,x);
   const closed=r=>{
    if(!r)return null;if(qc(r.a,I)===0){const d=total(r.d,t);return d&&add(start,d)}
    if(!r.a[0])return null;if(names(r.d).has(t)||r.a[0]<0n)return null;
    const at=scale(r.d,qd(I,qa(I,qn(r.a)))),g=atom(t,[0,0,Math.log2(qv(r.a))]);return add(at,mul(g,sub(start,at)));
   };
   return {lo:closed(lo),hi:closed(hi),down:lo,up:hi};
  };
  let sure_=[],lag_=null;const lags=()=>lag_??=lagged(),measure=()=>{shape=new Map();
   // Before the end of a list that differs only there: is that so in every trip?
   for(const w of ends.flatMap(q=>q.when||[]))if(!caps.has(text(w.d))&&[...names(w.d)].some(n=>marks_.has(n))&&![...names(w.d)].some(n=>later(n)&&!marks_.has(n))){
    const go=env=>{let y=w.d;for(const n of nums)y=y&&swap(y,marks.get(n),env.get(n));return y},b=go(before);
    if(b&&W.prove(b,p.facts)&&ends.every(q=>{const y=go(q.env);return y&&W.prove(y,q.facts)}))caps.set(text(w.d),w.d);
   }
   top.exact=[];for(const n of nums){const v=moves(q=>q.env.get(n),marks.get(n),before.get(n));
    // Where another number is known exactly, its formula says more than the test does.
    if((!v.lo||!v.hi)&&sure_.length){const w=moves(q=>{let y=q.env.get(n);for(const [x,f] of sure_)if(x!==marks.get(n))y=swap(y,x,f)||y;return y},marks.get(n),before.get(n));for(const [k,u] of [['lo','down'],['hi','up']])if(!v[k]&&w[k]){v[k]=w[k];v[u]=w[u]}}
    shape.set(n,v);if(v.lo&&v.hi&&same(v.lo,v.hi))top.exact.push([marks.get(n),v.lo]);
   if(!v.lo||!v.hi){const x=atom(marks.get(n)),up=!v.lo&&ends.every(q=>W.prove(sub(q.env.get(n),x),q.facts)),down=!v.hi&&ends.every(q=>W.prove(sub(x,q.env.get(n)),q.facts));if(up||down)tides.set(n,[up,down])}}};
  measure();
  // At least c and at most c: this one never changes, which can rule out whole branches.
  let still=false;for(const n of nums){const v=shape.get(n),c=v.hi&&constant(v.hi),low=W.low.get(marks.get(n));if(c&&low!==undefined&&qc(c,[low,1n])===0&&!(v.lo&&same(v.lo,v.hi))){v.lo=v.hi;still=true}}
  if(still||nums.some(n=>shape.get(n).lo||shape.get(n).hi)&&nums.some(n=>!shape.get(n).lo||!shape.get(n).hi)){const old=[ends,quits,shape,top.exact];sure_=top.exact;try{trip();measure();for(const [n,v] of old[2]){const w=shape.get(n);for(const k of ['lo','hi'])if(!w[k]&&v[k]){w[k]=v[k];const u=k==='lo'?'down':'up';w[u]=v[u]}}}catch(e){if(!(e instanceof Open))throw e;[ends,quits,shape,top.exact]=old}}
  // Numbers that are multiplied by something in every trip gain digits.
  const digits_=new Map();
  for(const n of nums){
   const x=marks.get(n),d=shape.get(n).down;
   // From zero, x -> a*x + d is at least d after a trip, and grows from there.
   if(W.low.get(x)===0n&&d&&qc(d.a,[2n,1n])>=0&&W.positive(d.d,p.facts)){digits_.set(x,sub(atom(t),one));continue}
   if(!(W.low.get(x)>=1n))continue;
   let gain=null;for(const q of ends){const y=q.env.get(n),r=W.under(y,q.facts,m=>m===x||invariant(m)),f=r&&[...r.values()].every(u=>u.m.get(x)?.[0]===1)&&W.settle(poly(terms(r).map(([c,m])=>[c,joined(m,new Map([[x,[-1,0,0]]]))]))),l=f&&W.log(f);if(!l){gain=null;break}gain=gain?W.lesser(gain,l):l}
   if(!(gain&&[...gain.values()].some(u=>u.c[0]>0n))&&ends.length===1){gain=null;  // two trips, or three
    const q=ends[0],now=new Map(nums.map(v=>[marks.get(v),q.env.get(v)])),at=y=>{const list=[];for(const [c,m] of terms(y)){let r=con(c);for(const [k,e] of m){if(e[1]||e[2]||!Number.isInteger(e[0])||e[0]<0||!now.has(k)&&!invariant(k))return null;for(let i=0;i<e[0];i++)r=mul(r,now.get(k)||atom(k))}list.push(r)}return add(zero,...list)};
    let y=now.get(x);for(let k=2;k<=3&&y;k++){y=at(y);const c=y?.get(key(atom(x).values().next().value.m))?.c;if(c&&qc(c,[2n,1n])>=0&&[...y.values()].every(u=>u.c[0]>0n&&W.plain(u.m))){digits_.set(x,scale(sub(atom(t),con(BigInt(k-1))),Q(1n,BigInt(k))));break}}
   }
   if(gain){const b=series(W,gain,t,atom(t),false)||null;if(b&&W.low.get(t)===0n){W.low.set(t,2n);const c=W.settle(b);W.low.set(t,0n);if(c)digits_.set(x,c)}}
  }
  if(how.upper&&!stack.length){how.upper(most(s));quit('done')}
  // The number of trips, at least. Each way to stay has to come to its end.
  let T=fixed,exact=!!fixed;
  if(!T&&s.k==='while'){
   const q=head(),way=measures(s.e,q),solve=w=>{
    if(!w)return null;
    if(w.of){const [a,b]=w.of.map(solve);if(a?.always||b?.always)return w.all?a?.always?b:a:{always:true};if(w.all){if(!a||!b)return null;const x=W.settle(a.T),y=W.settle(b.T);return x&&y?{T:W.lesser(x,y),exact:false}:null}return !a?b:!b?a:heavy(a.T)>=heavy(b.T)?{...a,exact:false}:{...b,exact:false}}
    if(w.m.some(m=>W.positive(m,[...head().facts,...p.facts])))return {always:true};
   let best=null;for(const m of w.m)for(const r of slow(m))if(r&&(!best||heavy(r.T)>heavy(best.T)||heavy(r.T)===heavy(best.T)&&r.exact&&!best.exact))best=r;return best;
   };
   const r=solve(way);if(r&&!r.always){T=r.T;exact=r.exact}
   // Newton's method where y runs ahead of x: a trip at y is followed by another as long as y^p > n.
   if(!how.upper)for(const f of Known.roots(s))if(!f.early&&!r?.always&&(!f.late||test(s.e,fork(p)).every(x=>x[1])))for(const n of [f.x,f.ahead].filter(n=>nums.includes(n))){const B=before.get(f.n),t=B instanceof Map&&falling(n,B,I,Number(f.p));if(t&&(!T||heavy(t)>heavy(T))){T=t;exact=false}}
  }
  // Every number with this remainder falls by a fixed step, until it is small.
  if(W.residue&&s.k==='while'&&!stack.length){
   const k=Known.settle(s)?.steady,x=k&&before.get(Known.settle(s).x);
   if(k&&k.side>0n&&k.M===W.residue.M&&k.r===W.residue.r&&x instanceof Map&&same(x,atom(W.residue.name))){const L=scale(sub(x,con(k.M*k.q0+k.r)),Q(BigInt(k.j),k.M*k.by));if(!T||heavy(L)>heavy(T)){T=L;exact=false}}
  }
  // Nobody knows how many trips: then their number has a name.
  if(W.free&&W.free===(s.self||s.line)&&s.k==='while'&&!stack.length){const n='trips('+(s.self||s.line)+')';W.low.set(n,0n);W.fixed.add(n);T=atom(n);exact=true}
  if(how.chain&&!stack.length&&s.k==='while'){
   const old=[ends,quits,shape],entry=new Map();W.chain=true;shape=null;
   try{for(const n of nums){const v=before.get(n),[a]=v.size===1?names(v):[];if(a&&W.fixed.has(a)&&a[0]!=='?'&&same(v,atom(a)))entry.set(marks.get(n),a)}
    trip();const r=undo(W,[...entry],ends.map(q=>({to:[...entry.keys()].map(x=>q.env.get(nums.find(n=>marks.get(n)===x))),facts:q.facts.slice(p.facts.length)})),p.facts);if(r&&(!T||heavy(r)>heavy(T))){T=r;exact=false}
   }catch(e){if(!(e instanceof Open))throw e}finally{W.chain=false;[ends,quits,shape]=old}
  }
  /* c * x^p > B while the loop goes on, and x' >= a*x - d. Then x >= a^t * x0 - s with
     s = d / (1-a), and the loop goes on as long as that is above R = (B/c)^(1/p). As
     R >= 1, it is enough that a^t * x0 > (1+s) * R. */
  function falling(n,B,c,root){
   const v=shape.get(n)?.down,b=W.settle(B),x0=W.settle(before.get(n)),u=b?.size===1&&[...b.values()][0],d=v&&constant(neg(v.d));if(!v||!d||!x0||v.a[0]<=0n||qc(v.a,I)>=0||!u||u.m.size!==1||u.c[0]<=0n||!W.positive(sub(b,con(c)),p.facts))return null;
   const [[k,[a,e,g]]]=u.m;if(e||g||a<=0||!W.low.has(k)||W.low.get(k)<1n)return null;
   const l=W.log(x0),s=Math.max(0,qv(d))/(1-qv(v.a)),more=Math.log2(1+s)+Math.max(0,Math.log2(qv(qd(u.c,c))))/root;
   return l&&scale(sub(l,add(scale(atom(k,[0,1,0]),Q(BigInt(Math.ceil(a/root*2**40)),1n<<40n)),con(Q(BigInt(Math.ceil(more*1024)+1),1024n)))),qdown(1/-Math.log2(qv(v.a))));
  }
  /* Several numbers move, each in its own way: n / 2^t falls while t rises. Their formulas by
     trip number t give a formula for the test. If that says yes for every t up to T, there are
     at least T trips. A term that is subtracted counts as it is at T, and one that is added
     as it is where it is least. t^2 is at most T * t, so n * t pays for t^2 / 2. */
  /* y = x says what y is one trip later, whatever it was before. So its formula is that of x
     with t - 1 for t, and it holds from the second test on. */
  function lagged(){
   if(ends.length!==1)return new Map();const out=new Map(),q=ends[0];
   const back=x=>{let r=zero;for(const [c,k] of terms(x)){const [a,b,e]=k.get(t)||[0,0,0];if(b||!Number.isInteger(a)||a<0||!Number.isInteger(e)||Math.abs(e)>8)return null;
    let y=poly([[c,mono([...k].map(([n,p])=>n===t?[n,[0,0,e]]:[n,p]))]]);y=scale(y,e>0?Q(1n,1n<<BigInt(e)):[1n<<BigInt(-e),1n]);for(let i=0;i<a;i++)y=mul(y,add(atom(t),con(-1n)));r=add(r,y)}return r};
   for(const n of nums){
    const v=shape.get(n);if(v.lo&&v.hi)continue;const r={};
    for(const side of ['lo','hi']){
     const w=(side==='lo'?W.under:W.above).call(W,q.env.get(n),q.facts,k=>!later(k)||marks_.has(k)&&k!==marks.get(n));let y=w&&zero;
     for(const [c,k] of w?terms(w):[]){const on=[...k].filter(([n])=>marks_.has(n));if(!on.length){y=y&&add(y,poly([[c,k]]));continue}
      const f=on.length===1&&k.size===1&&on[0][1][0]===1&&!on[0][1][1]&&!on[0][1][2]&&on[0][0]!==marks.get(n)&&shape.get(nums.find(v=>marks.get(v)===on[0][0]))?.[(c[0]>0n)===(side==='lo')?'lo':'hi'];y=y&&f?add(y,mul(poly([[c,none]]),f)):null}
     r[side]=y&&![...names(y)].some(n=>later(n)&&n!==t)?back(y):null;
    }
    if(r.lo||r.hi)out.set(marks.get(n),r);
   }
   return out;
  }
  function crossing(m){
   let y=zero,late_=false;
   const known=[...top.exact||[],...[...lags()].filter(([,r])=>r.lo&&r.hi&&same(r.lo,r.hi)).map(([n,r])=>[n,r.lo])];
   if([...names(m)].every(n=>!marks_.has(n)||known.some(x=>x[0]===n))){y=m;for(const [n,f] of known){if(lags().has(n)&&names(m).has(n))late_=true;y=y&&swap(y,n,f)}if(!y)return null}
   else for(const [c,k] of terms(m)){
    const on=[...k].filter(([n])=>marks_.has(n)),rest=new Map([...k].filter(([n])=>!marks_.has(n)));let r=poly([[c,mono([...rest])]]);
    if(!on.length){y=add(y,r);continue}
    if(!W.plain(rest)||on.some(([,q])=>q[1]||q[2]||!Number.isInteger(q[0])||q[0]<1))return null;
    const one_=on.length===1&&on[0][1][0]===1,side=c[0]>0n?'lo':'hi';if(!one_&&(side==='lo'||on.some(([n])=>W.low.get(n)===undefined)))return null;
    for(const [n,q] of on){const b=shape.get(nums.find(v=>marks.get(v)===n))?.[side]||(late_=true,lags().get(n)?.[side]);if(!b)return null;for(let i=0;i<q[0];i++)r=mul(r,b)}
    y=add(y,r);
   }
   // Such a formula is about the second test and later ones. The first has to say yes as well.
   const at_once=()=>{const q=fork(p);q.calls=[];return test(s.e,q).every(x=>x[1])};
   if(!names(y).has(t)||[...names(y)].some(n=>marks_.has(n)||later(n)&&n!==t))return null;
   const list=terms(y).map(([c,k])=>{const q=k.get(t)||[0,0,0];return {c,q,rest:mono([...k].filter(([n])=>n!==t))}});if(list.some(u=>u.q[1]||!Number.isInteger(u.q[0])||u.q[0]<0||!W.plain(u.rest)))return null;
   // R - B * t with one term B, such as n - i * i - i * t: at least (R - 1) / B trips.
   {const by=list.filter(u=>u.q[0]||u.q[2]);if(by.length===1&&by[0].q[0]===1&&!by[0].q[2]&&by[0].c[0]<0n&&by[0].rest.size&&!late_)return {T:mul(poly(terms(add(y,con(-1n))).filter(([,k])=>!k.has(t))),poly([[qd(I,qn(by[0].c)),over(by[0].rest)]])),exact:false}}
   const powers=[...new Set(list.filter(u=>u.c[0]>0n&&!u.q[2]).map(u=>u.q[0]))];
   const given_=[...p.facts,...(W.cap||[]).map(b=>sub(atom(b.x),b.lo))];
   for(const g of [...names(y)].filter(n=>n!==t&&W.low.get(n)>=(list.some(u=>u.q[2])?1n:0n)))for(const way of list.some(u=>u.q[2])?[[0,1,0]]:[[1,0,0],[.5,0,0]])for(const k of [1n,2n,3n,4n,8n])for(const pays_ of [...new Set([...powers,0])].sort((x,y)=>y-x)){
    const T=scale(atom(g,way),Q(1n,k)),sum=new Map();let good=true;
    for(const {c,q:[a,,e],rest} of list){
     const cut=c[0]>0n?e<0:e>0;let b=0,r=poly([[c,rest]]);
     if(cut)r=scale(mul(r,atom(g,[e/Number(k),0,0])),qdown(c[0]>0n?Math.pow(2,e/Number(k)):Math.pow(2,e/Number(k))*(1+1e-9)));
     if(c[0]<0n){b=e?0:Math.max(0,...powers.filter(v=>v<=a&&v<=pays_));for(let i=b;i<a;i++)r=mul(r,T)}
     else if(e){if(a)r=zero}
     else b=a;
     sum.set(b,add(sum.get(b)||zero,r));
    }
    // Where it is wrong for equal numbers, a proof is not worth a try.
    if([...sum.values()].some(r=>r.size&&value(r,()=>1000000n)<0))continue;
    for(const [b,r] of sum)if(!(b?W.prove(r,given_):W.positive(scale(r,[64n,1n]),given_))){good=false;break}   // the test compares whole numbers, so above 0 is enough
    if(good&&sum.has(0)&&(!late_||at_once()))return {T,exact:false};
   }
   if(!how.upper&&[...names(y)].some(n=>n!==t&&!W.sizes.includes(n)))W.steep=true;   // perhaps from some i on
   return null;
  }
  // m >= 1 while the loop goes on. How long, if it falls as fast as it can?
  function slow(m){
   const set=(top.exact||[]).filter(([,v])=>constant(v)),still_=y=>{for(const [n,v] of set)y=y&&swap(y,n,v);return y};m=still_(m)||m;
   const out=[],moved=[...names(m)].filter(n=>marks_.has(n)),now=q=>{let y=m;for(const n of nums)if(moved.includes(marks.get(n))){y=swap(y,marks.get(n),q.env.get(n));if(!y)return null}return still_(y)};
   let begin=m;for(const n of nums){begin=begin&&swap(begin,marks.get(n),before.get(n))}
   if(!moved.length||!begin)return out;
   // As one number M: the last letter of m stands for it.
   const linear=moved.find(n=>{const u=[...m.values()].filter(u=>u.m.has(n));return u.length===1&&u[0].m.size===1&&u[0].m.get(n)[0]===1&&(u[0].c[0]===1n||u[0].c[0]===-1n)&&u[0].c[1]===1n});
   if(linear){
    const M=W.fresh(1n),c=m.get(key(atom(linear).values().next().value.m)).c,back=scale(sub(atom(M),sub(m,scale(atom(linear),c))),c),turn=y=>swap(y,linear,back);marks_.add(M);
    // What was learned about the numbers one by one can hide how they move together.
    const at=(side,all)=>worst(ends.map(q=>{const y=now(q),z=y&&turn(y),facts=q.facts.filter(f=>all||!learned.has(f)).map(f=>names(f).has(linear)?turn(f):f).filter(Boolean);return z&&line(z,{facts},M,side)}),side,M);
    for(const all_ of learned.size?[false,true]:[true]){const r=at(1,all_);
    if(r&&qc(r.a,I)===0){
     const D=neg(r.d),k=constant(D);
     if(k?k[0]>0n:W.settle(strict(D))||W.positive(D,p.facts)){
      if(!names(D).has(t)){
       const inv=k?con(qd(I,k)):D.size===1&&[...D.values()][0].c[0]>0n?poly([[qd(I,[...D.values()][0].c),over([...D.values()][0].m)]]):null;
       const all=k&&at(-1,all_);
       if(inv)out.push({T:mul(begin,inv),exact:!!all&&qc(all.a,I)===0&&same(all.d,r.d)});
      }else{   // steps that grow: d*t^j + ... add up to at most c * T^(j+1)
       const u=W.settle(D),j=u&&Math.max(...[...u.values()].map(x=>x.m.get(t)?.[0]||0)),plain_=u&&[...u.values()].every(x=>[...x.m.keys()].every(n=>n===t)&&!x.m.get(t)?.[1]&&!x.m.get(t)?.[2]),b=W.settle(begin);
       if(plain_&&b){const c=[...u.values()].reduce((s,x)=>qa(s,x.c),Z);out.push({T:W.power(scale(b,qd(I,c)),1/(j+1)),exact:false})}
      }
     }
    }
    if(r&&r.a[0]>0n&&qc(r.a,I)<0&&!names(r.d).has(t)){   // m' >= m/k - c
     const c=constant(neg(r.d)),b=W.settle(begin);
     if(c&&b){const s=qd(qc(c,Z)>0?c:Z,qa(I,qn(r.a))),u=qc(s,I)>0?s:I,l=W.log(b);if(l)out.push({T:scale(sub(l,con(Q(BigInt(Math.ceil(Math.log2(qv(u))*1024)),1024n))),qdown(1/-Math.log2(qv(r.a)))),exact:false})}
     // m' >= a*m - (1-a)*s, for a number s that stays: then m + s falls by a factor, and it stops near s + 1.
     // log2(x + k + 1) <= digits(x) + log2(k + 1).
     if(!c){const y=scale(neg(r.d),qd(I,qa(I,qn(r.a)))),x=names(y).size===1&&[...names(y)][0],k=x&&constant(sub(y,atom(x)));if(k&&k[0]>=0n&&W.low.get(x)>=1n&&!marks_.has(x)){const b=W.settle(add(begin,y)),l=b&&W.log(b);if(l)out.push({T:scale(sub(l,add(atom(x,[0,1,0]),con(Q(BigInt(Math.ceil(Math.log2(qv(k)+1)*1024)),1024n)))),qdown(1/-Math.log2(qv(r.a)))),exact:false})}}
    }}
    marks_.delete(M);
   }
   // m = B - c * x^p, where x rises.
   if(moved.length===1){
    const x=moved[0],n=nums.find(n=>marks.get(n)===x),u=[...m.values()].filter(u=>u.m.has(x)),v=shape.get(n);
    if(u.length===1&&u[0].m.size===1&&u[0].c[0]>0n&&u[0].m.get(x)[0]>1&&!u[0].m.get(x)[1]&&!u[0].m.get(x)[2]&&v){const T=falling(n,neg(sub(m,new Map([[key(u[0].m),u[0]]]))),u[0].c,u[0].m.get(x)[0]);if(T)out.push({T,exact:false})}
    if(u.length===1&&u[0].m.size===1&&u[0].c[0]<0n&&!u[0].m.get(x)[1]&&!u[0].m.get(x)[2]&&W.low.get(x)!==undefined&&v.up){
     const a=u[0].m.get(x)[0],B=W.settle(sub(m,new Map([[key(u[0].m),u[0]]]))),goal=B&&W.power(scale(B,qd(I,qn(u[0].c))),1/a),x0=before.get(n);
     if(goal){
      const d=constant(v.up.d);
      if(qc(v.up.a,I)===0&&d&&d[0]>0n)out.push({T:scale(sub(goal,x0),qd(I,d)),exact:false});
      if(qc(v.up.a,I)>0&&d){const s=qa(constant(W.above(x0,p.facts,()=>false)||zero)??Z,qd(qc(d,Z)>0?d:Z,qa(v.up.a,[-1n,1n]))),l=W.log(goal);if(l&&(constant(x0)||W.above(x0,p.facts,()=>false)))out.push({T:scale(sub(l,con(Q(BigInt(Math.ceil(Math.log2(Math.max(1,qv(s)))*1024)),1024n))),qdown(1/Math.log2(qv(v.up.a)))),exact:false})}
     }
    }
   }
   if(!out.length){const r=squaring(m);if(r)out.push(r)}
   if(!out.some(r=>r.exact)&&(!out.length||!stack.length)){const r=crossing(m);if(r)out.push(r)}
   return out;
  }
  /* The test is p(x) < B, and x' is at most S * x^2 (or S, for x = 0), so with 2^s >= S
     digits(x') + s <= 2 * (digits(x) + s). After t trips p(x) has at most 2^t * K + w digits,
     with K = p's degree * (digits(x0) + s). The loop goes on while that is below digits(B), so
     T >= log2((digits(B) - w) / K) >= log2(digits(B)) - log2((w + 1) * K). */
  function squaring(m){
   const moved=[...names(m)].filter(n=>marks_.has(n)),x=moved[0],n=nums.find(n=>marks.get(n)===x);if(moved.length!==1||!n||how.upper||!(W.low.get(x)>=0n))return null;
   const whole=y=>{let s=0n,d=0;for(const [c,k] of terms(y)){if(c[0]<0n)continue;if([...k].some(([v,q])=>v!==x||q[1]||q[2]||!Number.isInteger(q[0])||q[0]<0))return null;s+=up_(c);d=Math.max(d,k.get(x)?.[0]||0)}return {s,d}},up_=c=>(c[0]+c[1]-1n)/c[1];
   const nexts=ends.map(q=>q.env.get(n)).map(y=>y instanceof Map?whole(y):null);if(!nexts.length||nexts.some(y=>!y||y.d>2))return null;
   const top_=whole(poly(terms(m).filter(([,k])=>k.has(x)).map(([c,k])=>[qn(c),k]))),below_=W.above(before.get(n),p.facts,()=>false),x0=below_&&constant(below_);if(!top_||!top_.d||!x0||x0[0]<0n)return null;
   let B=W.settle(poly(terms(m).filter(([,k])=>!k.has(x))));
   for(const b of W.cap||[])if(B&&names(B).has(b.x))B=swap(B,b.x,b.lo),B=B&&W.settle(B);
   const u=B&&[...B.values()].sort((a,b)=>weight(b.m)-weight(a.m))[0];if(!u||u.m.size!==1)return null;
   const [[v,q]]=u.m;if(!(q[0]>=1)||q[1]<0||q[2]<0||!(W.low.get(v)>=1n))return null;
   if(!W.sizes.includes(v)||!W.fixed.has(v)){W.steep=true;return null}
   const two=v=>v>1n?(v-1n).toString(2).length:0,s=nexts.reduce((a,y)=>y.s>a?y.s:a,0n),w=BigInt(two(up_([u.c[1],u.c[0]]))+(qc(u.c,I)<0?1:0)+two(top_.s)),K=BigInt(top_.d)*BigInt(digits(up_(x0))+two(s));
   W.low.set(LOG+v,BigInt(digits(W.low.get(v))));W.fixed.add(LOG+v);return {T:add(atom(LOG+v,[0,1,0]),con(-1n-BigInt(((w+1n)*K-1n).toString(2).length))),exact:false};
  }
  // A limit that may be below zero is still right, but its squares are not.
  // Inside of the first trips of a loop around this one, where i is small: n / i - i is least at the last of them.
  const early=T=>{
   if(!W.cap)return false;let y=zero;
   for(const [c,m] of terms(T)){let r=poly([[c,none]]);for(const [n,q] of m){const b=W.cap.find(b=>b.x===n);if(!b){r=mul(r,atom(n,q));continue}if(q[1]||q[2])return false;const at=(c[0]>0n)===(q[0]<0)?b.hi:b.lo;if(q[0]>0&&Number.isInteger(q[0])){for(let i=0;i<q[0];i++)r=mul(r,at)}else{const [u]=at.size===1?terms(at):[];if(!u||u[0][0]<=0n)return false;const v=Math.pow(qv(u[0]),q[0]);r=scale(mul(r,poly([[I,mono([...u[1]].map(([k,p])=>[k,p.map(v=>v*q[0])]))]])),c[0]>0n?qdown(v):qdown(v*(1+1e-9)))}}y=add(y,r)}
   return W.positive(y,p.facts);
  };
  let loose=false;if(T&&!W.prove(T,p.facts)&&!early(T)){exact=false;if(!W.prove(add(T,con(64n)),p.facts)){if(W.bold)loose=true;else T=null}}
  // Now that the numbers have limits, follow a trip again for what it costs.
  for(const [x,b] of digits_)W.bits.set(x,b);
  // A factor that falls to nothing is at least half as large as at first in the first half
  // of the trips. So in the second half the number has all those digits.
  const late=new Map();
  if(exact&&T&&!loose)for(const n of nums){
   const x=marks.get(n);if(!(W.low.get(x)>=1n))continue;let gain=null;
   for(const q of ends){
    let y=q.env.get(n);if(!y.size||![...y.values()].every(u=>u.m.get(x)?.[0]===1)){gain=null;break}y=poly(terms(y).map(([c,m])=>[c,joined(m,new Map([[x,[-1,0,0]]]))]));
    for(const v of nums){const f=shape.get(v).lo,a=f?.get(key(atom(t).values().next().value.m))?.c;if(!a||a[0]>=0n||[...f.values()].some(u=>u.m.has(t)&&u.m.size>1)||!constant(shape.get(v).down.d))continue;
     const B=sub(f,scale(atom(t),a)),k=qn(a);if(!same(T,add(scale(B,qd(I,k)),sub(T,scale(B,qd(I,k)))))||!constant(sub(scale(T,k),B))||qc(constant(sub(scale(T,k),B)),Z)>0)continue;
     const r=swap(y,marks.get(v),sub(scale(B,Q(1n,2n)),con(k)));if(r)y=r}
    const z=W.settle(y),l=z&&W.log(z),s=l&&W.settle(l);if(!s||!heavy(s)||!W.settle(add(s,con(-1n)))){gain=null;break}gain=gain?W.lesser(gain,s):s;
   }
   if(gain){const b=W.settle(mul(sub(scale(T,Q(1n,2n)),one),gain)),o=W.bits.get(x);if(b&&heavy(b)>(o?heavy(swap(o,t,T)||o):-1))late.set(x,b)}
  }
  if(nums.some(n=>{const v=shape.get(n);return v.lo||v.hi})||digits_.size){try{trip()}finally{}}
  const allowed=n=>!marks_.has(n)&&!later(n);let second=null;
  const free=(x,facts)=>{   // what a trip costs, at least, by its number t
   // A log of a number that is at least t has at least the digits of t.
   if([...names(x)].some(later))x=W.under(x,facts,n=>allowed(n)||marks_.has(n))||x;
   // The digits of c * 2^(e*t) are at most e*t + log2(c) + 1. They are paid back, so this many are enough.
   if([...x.values()].some(u=>u.c[0]<0n&&[...u.m].some(([n,q])=>marks_.has(n)&&q[1]===1&&!q[0]&&!q[2])))x=add(zero,...terms(x).map(([c,m])=>{
    const n=c[0]<0n&&[...m].find(([n,q])=>marks_.has(n)&&q[1]===1&&!q[0]&&!q[2])?.[0],h=n&&shape.get(nums.find(v=>marks.get(v)===n))?.hi,u=h?.size===1&&[...h.values()][0],e=u&&u.m.size===1&&u.m.get(t);
    if(!e||e[0]||e[1]||!(e[2]>0)||u.c[0]<=0n)return poly([[c,m]]);
    return mul(poly([[c,mono([...m].filter(([k])=>k!==n))]]),add(scale(atom(t),qn(qdown(-e[2]))),con(Q(BigInt(Math.ceil(Math.max(0,Math.log2(qv(u.c)))*1024))+1024n,1024n))));
   }));
   // i <= n, so log(i) / log(n) is at most 1.
   x=add(zero,...terms(x).map(([c,m])=>{
    const n=c[0]<0n&&[...m].find(([n,q])=>marks_.has(n)&&q[1]>0&&!q[0]&&!q[2]),g=n&&[...m].find(([g,q])=>!marks_.has(g)&&q[1]<=-n[1][1]&&!q[0]&&!q[2]);
    if(!g||!W.prove(sub(atom(g[0]),atom(n[0])),facts))return poly([[c,m]]);
    const left=new Map(m);left.delete(n[0]);const b=g[1][1]+n[1][1];if(b)left.set(g[0],[0,b,0]);else left.delete(g[0]);return poly([[c,mono([...left])]]);
   }));
   // i >= t, so the root of i is at least the root of t.
   if([...x.values()].some(u=>[...u.m].some(([n,q])=>marks_.has(n)&&!Number.isInteger(q[0]))))x=add(zero,...terms(x).map(([c,m])=>{
    let r=poly([[c,none]]);
    for(const [n,q] of m){
     const lo=c[0]>0n&&marks_.has(n)&&!Number.isInteger(q[0])&&q[0]>0&&!q[1]&&!q[2]&&(l=>l&&W.settle(l))(shape.get(nums.find(v=>marks.get(v)===n))?.lo),u=lo&&[...lo.values()].filter(u=>u.m.size===1&&qc(u.c,I)>=0&&[...u.m.values()].every(q=>q[0]===1&&!q[1]&&!q[2]))[0];
     r=mul(r,u?atom([...u.m.keys()][0],[q[0],0,0]):atom(n,q));
    }
    return r;
   }));
   if([...x.values()].some(u=>[...u.m].some(([n,q])=>marks_.has(n)&&q[1]>0)))x=add(zero,...terms(x).map(([c,m])=>{
    let r=poly([[c,none]]);
    for(const [n,q] of m){
     const lo=marks_.has(n)&&q[1]>0&&!q[2]&&q[0]>=0&&Number.isInteger(q[0])&&c[0]>0n&&(l=>l&&W.settle(l))(shape.get(nums.find(v=>marks.get(v)===n))?.lo),u=lo&&[...lo.values()].filter(u=>u.m.size===1&&qc(u.c,I)>=0&&[...u.m.values()][0][0]===1&&![...u.m.values()][0][2]).sort((a,b)=>weight(b.m)-weight(a.m))[0];
     r=u?mul(mul(r,W.power(lo,q[0]||0)),atom([...u.m.keys()][0],[0,q[1],0])):mul(r,atom(n,q));
    }
    return r;
   }));
   let y=zero;for(const [n,v] of top.exact||[])if([...x.values()].every(u=>!((u.m.get(n)?.[0]||0)<0)))x=swap(x,n,v)||x;
   for(const [c,m] of terms(x)){
    const u=[...m].find(([n,q])=>marks_.has(n)&&q[0]<0);if(!u){y=add(y,poly([[c,m]]));continue}
    const n=nums.find(n=>marks.get(n)===u[0]),h=shape.get(n)?.hi;if(c[0]<0n||u[1][0]!==-1||u[1][1]||u[1][2]||!h)continue;
    const a=h.get(key(atom(t).values().next().value.m))?.c,b=constant(a?sub(h,scale(atom(t),a)):h);if(!b||a&&a[0]<=0n)continue;
    const r=a?qd(b,a):b,up=r[0]>0n?(r[0]+r[1]-1n)/r[1]:1n,name=t+'+'+up;W.low.set(name,1n);
    y=add(y,poly([[qd(c,a||[up,1n]),joined(new Map([...m].filter(([k])=>k!==u[0])),a?new Map([[name,[1,0,0]]]):none)]]));
   }
   for(const [n,v] of top.exact||[])y=swap(y,n,v)||y;
   return W.under(y,facts,allowed);
  };
  if(late.size){
   const old=[ends,quits],bits=new Map(W.bits);for(const [x,b] of late)W.bits.set(x,b);
   try{trip();const cs=ends.map(q=>W.settle(poly(terms(free(q.cost,q.facts)||one).filter(([c,m])=>!(c[0]>0n&&m.has(t))))));if(cs.length&&cs.every(Boolean))second=W.settle(mul(scale(T,Q(1n,2n)),cs.reduce((x,y)=>W.lesser(x,y))))}finally{[ends,quits]=old;W.bits=bits}
  }
  const costs=ends.map(q=>free(q.cost,q.facts)||one),least=list=>!list.length?zero:list.reduce((x,y)=>{if(same(x,y))return x;const a=W.settle(x),b=W.settle(y);return a&&b?W.lesser(a,b):W.prove(sub(y,x),head().facts)?x:W.prove(sub(x,y),head().facts)?y:one});
  /* What a trip costs pays for how far it gets: if m falls by at most k times the cost of the
     trip, all trips together cost at least m / k, however many there are. */
  const pays=w=>{
   if(!w)return null;
   if(w.of){const [a,b]=w.of.map(pays);return w.all?a&&b&&W.lesser(a,b):!a?b:!b?a:heavy(a)>=heavy(b)?a:b}
   let best=null;
   for(const m of w.m){
    let begin=m;for(const n of nums)begin=begin&&swap(begin,marks.get(n),before.get(n));begin=begin&&W.settle(begin);if(!begin||best&&heavy(begin)<=heavy(best)||T&&heavy(begin)<=heavy(T))continue;
    const after=ends.map(q=>{let y=m;const list=[];for(const n of nums)list.push([marks.get(n),q.env.get(n)]);const out=[];for(const [c,k] of terms(y)){let r=con(c);for(const [n,e] of k){const v=list.find(x=>x[0]===n);if(!v){r=mul(r,atom(n,e));continue}if(e[1]||e[2]||e[0]<0||!Number.isInteger(e[0]))return null;for(let i=0;i<e[0];i++)r=mul(r,v[1])}out.push(r)}return add(zero,...out)});
    if(after.some(x=>!x))continue;
    for(let k=1n;k<=4096n;k*=4n)if(ends.every((q,i)=>W.prove(add(scale(q.cost,[k,1n]),sub(after[i],m)),q.facts))){best=scale(begin,Q(1n,k));break}
   }
   return best;
  };
  const add_=(x)=>{if(!x)return null;const s=W.settle(x);return s};
  const out=fork(p);out.wave=p.wave;
  if(ends.length){
   const each=least(costs),options=[];
   const sums=(x,T,exact)=>{const list=[];if(loose){const y=W.settle(x),z=y&&poly(terms(y).filter(([,m])=>!m.has(t)&&![...m.keys()].some(n=>n.startsWith(t+'+'))));if(z)list.push(mul(z,T));return list}
    const r=T&&series(W,x,t,T,exact);if(r)list.push(r);const y=W.settle(x);if(y&&y!==x&&T){const r=series(W,y,t,T,exact);if(r)list.push(r)}
    const c=constant(x.get('')?con(x.get('').c):one);if(T)list.push(T);
    // One trip alone, the first.
    if(T&&W.positive(T,p.facts)){const f=poly(terms(x).filter(([,m])=>{const q=m.get(t);return !q||!q[0]}).map(([c,m])=>[c,mono([...m].filter(([n])=>n!==t))]));if(![...x.values()].some(u=>[...u.m.keys()].some(n=>n.startsWith(t+'+'))))list.push(f)}
    return list};
   for(const x of sums(each,T,exact)){const y=add_(x);if(y)options.push(y);if(W.bold||!y&&W.prove(x,p.facts))options.push(x)}
   const extra=s.k==='while'&&T&&!loose&&!how.upper&&!W.prime?sifting(T):null;if(extra)options.push(extra);
   const missed=T&&exact&&!loose&&!how.upper&&!stack.length?missing(T):null;if(missed){const y=add_(missed);if(y)options.push(y)}
   const steps=T&&!loose&&!how.upper?chaining(T):null;if(steps)options.push(steps);
   // The first trip as it really is.
   if(s.k==='while'&&!stack.length&&!how.upper){
    // It is an extra, so it gets a part of the effort only.
    const q=fork(p),all=W.left;q.cost=zero;q.calls=[];q.wave=[];const old=[ends,quits];W.left=all>>1;
    try{const starts=test(s.e,q);if(starts.every(x=>x[1])){const outs_=[],done_=block(s.body,starts.map(x=>x[0]),outs_).concat(outs_),cs=done_.map(q=>W.under(q.cost,q.facts,n=>!later(n)));if(cs.length&&cs.every(Boolean)){const y=add_(least(cs));if(y)options.push(y)}}}catch(e){if(!(e instanceof Open))throw e}finally{W.left+=all-(all>>1)}
    [ends,quits]=old;
   }
   // The first sqrt(T) / 2 trips alone, for a loop inside that has fewer and fewer trips, or none in the end.
   if(s.k==='while'&&!stack.length&&T&&!loose&&!how.upper&&!W.cap&&s.body.some(x=>x.k==='while'||x.k==='for')&&W.settle(T)){
    const M=scale(W.power(W.settle(T),.5),Q(1n,2n)),old=[ends,quits],all=W.left;W.left=all>>1;
    W.cap=(top.exact||[]).flatMap(([x,v])=>{const c=constant(sub(v,atom(t)));return c&&c[0]>0n?[{x,lo:con(c),hi:M}]:[]}).filter(b=>qc(constant(b.lo),I)===0);
    try{if(W.cap.length&&W.positive(sub(M,one),p.facts)){trip();const x=least(ends.map(q=>free(q.cost,q.facts)||one)),r=series(W,x,t,sub(M,one),true),y=r&&add_(r);if(y)options.push(y)}}
    catch(e){if(!(e instanceof Open))throw e}finally{W.cap=null;[ends,quits]=old;W.left+=all-(all>>1)}
   }
   // The second half of the trips alone, where i is at least half of the last one.
   if(W.steep&&s.k==='while'&&!stack.length&&T&&!loose&&!how.upper&&!W.cap&&W.settle(T)){
    const M=scale(W.settle(T),Q(1n,2n)),old=[ends,quits],all=W.left;W.left=all>>1;
    W.cap=(top.exact||[]).flatMap(([x,v])=>{const c=constant(sub(v,atom(t)));return c&&c[0]>=0n?[{x,lo:M,hi:add(T,con(c),one)}]:[]});
    try{if(W.cap.length&&W.positive(sub(M,one),p.facts)){trip();const x=least(ends.map(q=>free(q.cost,q.facts)||one));
     let z=zero;for(const [c,m] of terms(x)){const q=m.get(t);if(!q){z=add(z,poly([[c,m]]));continue}if(q[0]<0||q[1]||q[2]||c[0]<0n){if(c[0]<0n){z=null;break}continue}z=add(z,mul(poly([[c,mono([...m].filter(([n])=>n!==t))]]),W.power(M,q[0])))}   // t is M or more
     const y=z&&add_(mul(z,sub(M,one)));if(y)options.push(y)}}
    catch(e){if(!(e instanceof Open))throw e}finally{W.cap=null;W.steep=false;[ends,quits]=old;W.left+=all-(all>>1)}
   }
   // The first trips alone, where later ones say less.
   if(W.bold&&T&&!loose&&W.settle(T)&&[...each.values()].some(u=>u.c[0]<0n)){const x=series(W,each,t,scale(W.power(W.settle(T),.5),Q(1n,2n)),true);if(x)options.push(x)}
   if(T&&!loose&&W.settle(T)&&[...each.values()].some(u=>u.c[0]<0n&&u.m.has(t)))for(const k of [2n,8n]){const x=add_(series(W,each,t,scale(T,[1n,k]),true));if(x)options.push(x)}
   // What a trip costs in any case, whatever its number is.
   if(T&&!loose&&[...each.values()].some(u=>u.c[0]<0n&&u.m.has(t))){
    const cs=ends.map(q=>W.under(q.cost,q.facts,n=>allowed(n)&&n!==t));if(cs.every(Boolean)){const c=least(cs),x=mul(c,T),y=add_(x);if(y)options.push(y);else if(W.prove(x,p.facts))options.push(x)}
   }
   // What happens in every k-th trip.
   for(const w of ends.flatMap(q=>q.wave.filter(w=>w.t===t&&w.hit))){
    const hits=ends.filter(q=>q.wave.some(u=>u.t===t&&u.k===w.k&&u.hit)),x=least(hits.map(q=>costs[ends.indexOf(q)])),y=W.settle(x);
    if(y&&T&&!loose){const n=add(scale(T,[1n,w.k]),con(-1n)),z=poly(terms(y).map(([c,m])=>[qm(c,qdown(Math.pow(Number(w.k),m.get(t)?.[0]||0))),m]));if(W.positive(n,p.facts))for(const r of sums(z,n,false)){const v=add_(r);if(v)options.push(v)}}
   }
   if(second)options.push(second);
   if(s.k==='while'){const x=pays(measures(s.e,head()));if(x)options.push(x)}
   const best=options.length?options.reduce((x,y)=>grade(y)>grade(x)||grade(y)===grade(x)&&total_(y)>total_(x)?y:x):zero;
   const full=options.length?options[0]===best||grade(options[0])<grade(best)?best:options[0]:zero;
   pay(out,full);
   const link=s.k==='while'&&!how.upper&&Known.chain(s);
   if(link){const xs=[link.x,link.y].map(n=>before.get(n)),c=W.under(each,p.facts,()=>false),k=c&&constant(c);if(xs.every(x=>x instanceof Map))out.chains=[...(p.chains||[]),{of:s,xs,each:k&&qc(k,I)>0?k:I}]}
   if(T&&!stack.length)report.push({line:s.self||s.line,T:W.settle(T)||null});
   for(const q of ends){const m=W.under(q.mem,q.facts,allowed),v=m&&W.settle(m);if(v&&names(v).has(t)&&T&&!loose){const r=last(v,T);if(r)out.mem=heavier(out.mem,r)}else if(v&&T&&W.positive(T,p.facts)&&ends.length===1)out.mem=heavier(out.mem,v)}
  }
  // A number that goes up by 1 in every trip, from c.
  function counters(){return s.k==='while'?nums.map(n=>{const v=shape.get(n),c=constant(before.get(n)),one_=r=>r&&qc(r.a,I)===0&&same(r.d,one);return c&&c[1]===1n&&one_(v.down)&&one_(v.up)?{n,c:c[0]}:null}).filter(Boolean):[]}
  /* for i = 1 .. T, and inside: j = J, then while i % j != 0: j = j / k. After l trips j is at
     least J / (2 * k^l), and at most T / j of the numbers i can be divided by j. While k^l <= sqrt(J)
     that makes 4 * sqrt(J) of them in all, as T <= J. All others make log_k(sqrt(J)) - 1 trips
     or more (seldom in Decided.lean). Each has a remainder, a test and a division. */
  function missing(T){
   const c=counters().find(x=>x.c===1n);if(!c)return null;
   for(const [at,w] of s.body.entries()){
    const e=w.k==='while'&&w.e;if(!e||e.k!=='binary'||e.op!=='!='||e.b.k!=='num'||BigInt(e.b.v)!==0n||e.a.k!=='binary'||e.a.op!=='%'||e.a.a.k!=='name'||e.a.a.name!==c.n||e.a.b.k!=='name')continue;
    const j=e.a.b.name,from=s.body.slice(0,at),b=from.at(-1),J=b&&['let','var','set'].includes(b.k)&&b.name===j&&b.e.k==='name'&&!written.includes(b.e.name)&&before.get(b.e.name);
    if(!(J instanceof Map)||from.slice(0,-1).some(x=>!['let','var','set'].includes(x.k)||x.name===c.n))continue;
    // In the loop j is 2 or more, because 1 divides every i. So a way out for j < 2 is never taken.
    let k=null,ok=true;for(const x of w.body){
     if(['let','var','set'].includes(x.k)){if(x.name===c.n)ok=false;else if(x.name===j){const d=x.e;if(k||d.k!=='binary'||d.op!=='/'||d.a.k!=='name'||d.a.name!==j||d.b.k!=='num'||!(BigInt(d.b.v)>=2n))ok=false;else k=BigInt(d.b.v)}}
     else if(x.k==='if'&&!k&&!x.no.length&&x.e.k==='binary'&&x.e.op==='<'&&x.e.a.k==='name'&&x.e.a.name===j&&x.e.b.k==='num'&&BigInt(x.e.b.v)<=2n);
     else ok=false;
    }
    const S=W.settle(J),u=S?.size===1&&[...S.values()][0];if(!ok||!k||!u||qc(u.c,I)||u.m.size!==1||[...u.m.values()].some(q=>q[0]!==1||q[1]||q[2])||!W.prove(sub(J,T),p.facts))continue;
    const [n]=u.m.keys(),K=add(atom(n,[0,1,0]),con(-1n)),trips=add(scale(K,qdown(1/(2*Math.log2(Number(k))))),con(-1n));
    const rest=W.settle(sub(T,scale(atom(n,[.5,0,0]),con_(4n)))),L=W.settle(trips);if(rest&&L)return scale(mul(rest,L),con_(3n));
   }
   return null;
  }
  /* Trips in which this number is prime. From U/16 + 4 to U - 1 there are at least
     U / (8 * log U) of them, for every U from 32 up (primes_window in Primes.lean, Chebyshev). */
  function sifting(T){
   const U=W.settle(T),u=U?.size===1&&[...U.values()][0];if(!u||u.m.size!==1||qc(W.floor(U)||Z,[32n,1n])<0)return null;
   const [[z,[a,b,e]]]=u.m;if(b||e||!(a>=1)||!Number.isInteger(a))return null;
   const c=counters().find(({n,c})=>c>=0n&&c<=4n&&Known.sieves(s,n,find));if(!c)return null;
   const old=[ends,quits],all=W.left,x=marks.get(c.n);W.left=40000;W.prime=x;   // this one is rare, and gets an effort of its own
   try{
    trip();const cs=ends.map(q=>W.settle(W.under(q.cost,q.facts,n=>allowed(n)&&n!==t||n===x)||zero));if(!cs.length||!cs.every(Boolean))return null;
    let y=cs.reduce((x,y)=>W.lesser(x,y)),r=zero;
    for(const [k,m] of terms(y)){
     const p=m.get(x)||[0,0,0],rest=poly([[k,mono([...m].filter(([n])=>n!==x))]]);if(p[2]||p[0]<0||p[1]<0)return null;
     const w=k[0]>0n?p[1]?null:p[0]?W.power(scale(U,Q(1n,16n)),p[0]):one:p[1]?null:p[0]?W.power(add(T,con(c.c)),p[0]):one;
     if(!w){if(k[0]>0n)continue;return null}r=add(r,mul(rest,w));
    }
    // digits(k * z^a) <= a * digits(z) + digits(k), and digits(z) >= 1.
    const long_=BigInt(a)+(qc(u.c,I)>0?BigInt(digits((u.c[0]+u.c[1]-1n)/u.c[1])):0n),many=poly([[qm(u.c,Q(1n,8n*long_)),joined(u.m,new Map([[z,[0,-1,0]]]))]]);
    return add_(mul(many,r));
   }catch(e){if(!(e instanceof Open))throw e;return null}finally{W.prime=undefined;W.left=all-Math.min(all>>1,40000-W.left);[ends,quits]=old}
  }
  // All chains of remainders of (M, i) or (i, M) for i = 1, ..., M - 1: M/8 * ln(M/2) steps.
  function chaining(T){
   if(!ends.every(q=>q.chains?.length))return null;let best=null;
   for(const {n,c} of counters().filter(x=>x.c>=0n&&x.c<=1n))for(const h of ends[0].chains){
    const x=marks.get(n),i=h.xs.findIndex(y=>same(y,atom(x)));if(i<0||!ends.every(q=>q.chains.some(g=>g.of===h.of&&g.xs.every((y,j)=>same(y,h.xs[j])))))continue;
    const M=h.xs[1-i],m=M.size===1&&[...M.values()][0];if(!m||m.m.size!==1||[...names(M)].some(n=>!allowed(n)||n===t))continue;const [[z,[a,b,e]]]=m.m;if(a!==1||b||e||m.c[1]!==1n||m.c[0]<1n)continue;
    if(!W.positive(M,p.facts)||!W.prove(sub(add(T,con(c)),M),p.facts))continue;
    // ln(M/2) >= 0.69 * (digits(z) - 2)
    const r=scale(mul(M,add(atom(z,[0,1,0]),con(-2n))),qm(Q(69n,800n),h.each)),y=add_(r)||r;if(!best||heavy(y)>heavy(best))best=y;
   }
   return best;
  }
  /* The other direction: m >= 1 holds at the start of trip t, and m is at most B - k * t^j
     there. So there are at most (B / k)^(1/j) + 1 trips. */
  /* The test is over at trip T if its formula says no there, whatever happens before. T is
     c * digits(S) + d, or c * r + d where r is the whole root of S, or c * S + d. S is the sum
     of the numbers at the start, without their signs. */
  function past(m){
   let u=m,late_=false;for(const [x,f] of top.exact||[])u=u&&swap(u,x,f);if(!u)return null;
   for(const [x,r] of names(u).size?lags():[])if(names(u).has(x)&&r.lo&&r.hi&&same(r.lo,r.hi)){u=swap(u,x,r.lo);late_=true;if(!u)return null}
   if([...names(u)].some(n=>marks_.has(n))){
    const old=u;u=zero;
    for(const [c,k] of terms(old)){
     const on=[...k].filter(([n])=>marks_.has(n));if(!on.length){u=add(u,poly([[c,k]]));continue}
     const v=shape.get(nums.find(v=>marks.get(v)===on[0][0])),side=c[0]>0n?'hi':'lo',f=v[side]||(late_=true,lags().get(on[0][0])?.[side]);if(on.length>1||k.size>1||on[0][1][0]!==1||on[0][1][1]||on[0][1][2]||!f)return null;
     u=add(u,mul(poly([[c,none]]),f));
    }
   }
   const inputs=[...names(u)].filter(n=>n!==t);if(!names(u).has(t)||!inputs.length||inputs.some(n=>marks_.has(n)||later(n)||n.startsWith('len(')))return null;
   const one_=inputs.length===1,list=[];
   for(const [c,k] of terms(u)){
    let p=0;for(const [n,q] of k)if(n!==t){if(q[1]||q[2]||!Number.isInteger(q[0])||q[0]<1)return null;p+=q[0]}
    const [a,b,e]=k.get(t)||[0,0,0];if(b||!Number.isInteger(a)||a<0)return null;
    const plain=!p||W.plain(new Map([...k].filter(([n])=>n!==t)));let v=c;
    if(p&&!plain)v=c[0]>0n?c:qn(c);            // its size counts, whatever its sign
    if(v[0]<0n&&p&&!one_)continue;             // S may be all the other one
    list.push({c:v,p,a,e:v[0]>0n?Math.ceil(e):Math.floor(e)});
   }
   if(!list.some(x=>x.c[0]<0n&&(x.a||x.e>0)))return null;
   const fast=list.some(x=>x.e>0||x.e<0),scale_=list.reduce((d,x)=>d*x.c[1]/gcd(d,x.c[1]),1n);
   const binomial=(c,d,n)=>{let out=[1n];for(let i=0;i<n;i++){const next=Array(out.length+1).fill(0n);out.forEach((v,j)=>{next[j]+=v*d;next[j+1]+=v*c});out=next}return out};
   for(const way of fast?['log']:['root','plain'])for(const c of [1n,2n,3n,4n,8n])for(const d of [0n,1n,2n,4n,8n,16n]){
    // All as c * z^a * 2^(b*z), where z is the number of digits, or the root, or S.
    if(late_&&way!=='log'&&!d)continue;
    const sum=new Map(),put=(v,a,b)=>{const k=a+' '+b;sum.set(k,(sum.get(k)||0n)+v)};let ok=true;
    for(const x of list){
     let v=x.c[0]*(scale_/x.c[1]),b=0,base=[1n];
     if(way==='log'){
      // S < 2^z, and what is taken away is at least that much at S = 0.
      if(v>0n)b=x.p;else if(x.p)continue;
      b+=x.e*Number(c);const s=x.e*Number(d);
      if(s>=0)v*=1n<<BigInt(s);else if(v>0n)v=-(-v>>BigInt(-s));else v=-(-v>>BigInt(-s));
     }else if(way==='root'){if(v>0n)base=binomial(1n,2n,x.p).reduce((o,w,j)=>{o[j+x.p]=w;return o},Array(2*x.p+1).fill(0n));else base=[...Array(2*x.p).fill(0n),1n]}
     else base=[...Array(x.p).fill(0n),1n];
     const steps=binomial(c,d,x.a);base.forEach((w,i)=>steps.forEach((y,j)=>{if(w*y)put(v*w*y,i+j,b)}));
    }
    const all=[...sum].filter(([,v])=>v).map(([k,v])=>[v,...k.split(' ').map(Number)]).sort((x,y)=>y[2]-x[2]||y[1]-x[1]);
    // Never above 0: tried up to 64, and from there the first term gains on all the others.
    const at=z=>{const low=Math.min(0,...all.map(x=>x[2]));return all.reduce((s,[v,a,b])=>s+v*BigInt(z)**BigInt(a)*(1n<<BigInt((b-low)*z)),0n)};
    if(!all.length||all[0][0]>0n||all.some(x=>x[2]<all[0][2]&&x[1]-all[0][1]>40*(all[0][2]-x[2]))||all.length>1&&all.some(x=>Math.abs(x[2])>64))continue;
    for(let z=way==='log'?1:0;z<=64&&ok;z++)if(at(z)>0n)ok=false;
    if(!ok)continue;
    // Over after a few trips for every S from K on? Below K this limit is a number.
    if(one_)for(let T=late_?1n:0n;T<5n;T++)for(const K of [1n,2n,4n,16n,64n]){
     const f=[];let most_=0;for(const x of list){let v=x.c[0]*(scale_/x.c[1])*T**BigInt(x.a);const s=x.e*Number(T);if(s>=0)v*=1n<<BigInt(s);else v=v>0n?-(-v>>BigInt(-s)):-(-v>>BigInt(-s));f[x.p]=(f[x.p]||0n)+v;most_=Math.max(most_,x.p)}
     // As K + z with z from 0 up, no coefficient is above 0.
     const g=Array(most_+1).fill(0n);f.forEach((v,p)=>{if(v)binomial(1n,K,p).forEach((w,i)=>{g[i]+=v*w})});
     if(g.every(v=>v<=0n)){const small=c*(way==='log'?BigInt(digits(K)):K)+d;return {past:'few',c:0n,d:small>T?small:T,m:inputs}}
    }
    return {past:way,c,d,m:inputs};
   }
   return null;
  }
  function most(s){
   const out=[],ways=[],list=w=>{if(!w)return;if(w.of){if(w.all)w.of.forEach(list)}else if(!w.apart)ways.push(...w.m)};   // != can jump over its end
  list(s.k==='while'?measures(s.e,head()):null);
   /* A test such as x % k == c is true at least once in k trips if x moves by one fixed step in
      all other trips. If m halves each time it is true, there are at most k * (log m + 1) trips. */
   const after=(y,q)=>{const list=[];for(const [c,k] of terms(y)){let r=con(c);for(const [n,e] of k){const v=nums.find(v=>marks.get(v)===n);if(!v){r=mul(r,atom(n,e));continue}if(e[1]||e[2]||e[0]<0||!Number.isInteger(e[0]))return null;for(let i=0;i<e[0];i++)r=mul(r,q.env.get(v))}list.push(r)}return add(zero,...list)};
   for(const {e,k,c,x} of ends[0]?.beats||[]){
    const at=ends.map(q=>q.beats?.filter(b=>b.e===e)||[]);if(c<0n||c>=k||at.some((b,i)=>b.length!==1||!same(b[0].x,x)||!W.prove(x,ends[i].facts))||!at.some(b=>b[0].hit))continue;
    const steps=ends.filter((_,i)=>!at[i][0].hit).map(q=>{const y=after(x,q);return y&&constant(sub(y,x))});if(!steps.every(d=>d&&d[1]===1n&&d[0]===steps[0][0]&&gcd(d[0],k)===1n))continue;
    // A trip may also raise m by up to c, if the next halving makes up for all of these.
    for(const m of ways){
     const now=ends.map(q=>after(m,q));if(now.some(y=>!y))continue;
     const c=now.reduce((s,y,i)=>{const d=at[i][0].hit?null:constant(sub(y,m));return d&&d[1]===1n&&d[0]>s?d[0]:s},0n);
     if(!ends.every((q,i)=>W.prove(at[i][0].hit?sub(add(m,con(-c*(k-1n))),scale(now[i],[2n,1n])):sub(add(m,con(c)),now[i]),q.facts)))continue;
     let u=m;for(const n of nums)u=u&&swap(u,marks.get(n),before.get(n));if(u&&![...names(u)].some(later)&&[...u.values()].every(x=>[...x.m.values()].every(q=>!q[1]&&!q[2]&&q[0]>0&&Number.isInteger(q[0]))))out.push({beat:k,p:1,k:I,m:u});
    }
   }
   /* Trips of several kinds, each paid from a quantity of its own that no other trip raises:
      so many that halve x, and so many that raise d while d * d stays below. */
   if(ends.length>1&&ends.length<7){
    const fits_=u=>u&&![...names(u)].some(later)&&[...u.values()].every(x=>[...x.m.values()].every(q=>!q[1]&&!q[2]&&q[0]>0&&Number.isInteger(q[0]))),begin=y=>{for(const n of nums)y=y&&swap(y,marks.get(n),before.get(n));return fits_(y)?y:null};
    const all=[...ways,...nums.map(n=>atom(marks.get(n))).filter((x,i)=>W.low.get(marks.get(nums[i]))>=0n&&ends.every(q=>W.prove(strict(x),q.facts)))],found=ends.map(()=>null),put=(i,r)=>{if(!found[i]||r.rank<found[i].rank)found[i]=r};
    for(const y of all){
     const now=ends.map(q=>after(y,q)),y0=begin(y);if(!y0||!now.every((z,i)=>z&&W.prove(sub(y,z),ends[i].facts)))continue;
     now.forEach((z,i)=>{if(W.prove(sub(y,scale(z,[2n,1n])),ends[i].facts))put(i,{id:'half '+text(y),rank:0,half:true,p:1,k:I,m:y0});else if(W.prove(strict(sub(y,z)),ends[i].facts))put(i,{id:'step '+text(y),rank:9,p:1,k:I,m:y0})});
    }
    for(const y of ways)for(const n of nums){   // c * x^p stays below B
     const x=marks.get(n),u=[...y.values()].filter(u=>u.m.has(x));if(u.length!==1||u[0].m.size>1||u[0].c[0]>=0n||W.low.get(x)===undefined)continue;
     const [p,b,e]=u[0].m.get(x),B=sub(y,new Map([[key(u[0].m),u[0]]])),B0=begin(B);if(b||e||p<2||!Number.isInteger(p)||!B0)continue;
     if(!ends.every(q=>{const z=after(B,q);return z&&W.prove(sub(B,z),q.facts)&&W.prove(sub(q.env.get(n),atom(x)),q.facts)}))continue;
     ends.forEach((q,i)=>{if(W.prove(strict(sub(q.env.get(n),atom(x))),q.facts))put(i,{id:x+' in '+text(y),rank:9-p,p,k:qn(u[0].c),m:B0})});
    }
    if(found.every(Boolean)&&found.some(r=>r.rank<9)){out.push({sum:[...new Map(found.map(r=>[r.id,r])).values()]})}
   }
   for(const m of ways){const r=past(m);if(r)out.push(r)}
   for(const m of ways){
    let u=zero;
    for(const [c,k] of terms(m)){
     let r=poly([[c,none]]);
     for(const [n,q] of k){if(q[1]||q[2]||q[0]<0||!Number.isInteger(q[0])){r=null;break}
      const v=marks_.has(n)?shape.get(nums.find(v=>marks.get(v)===n)):null,f=v?c[0]<0n?v.lo:v.hi:atom(n);if(!f||v&&(k.size>1||q[0]>1)&&!(c[0]<0n&&W.settle(f))){r=null;break}
      r=mul(r,W.power(f,q[0]));}
     if(!r){u=null;break}u=add(u,r);
    }
    if(!u||[...names(u)].some(later))continue;
    // At most n / i: together with other trips of a loop where i goes up, that is a harmonic sum.
    const q=[...names(u)].find(n=>W.shares.has(n));
    if(q){
     const {of,by}=W.shares.get(q),c=u.get(key(atom(q).values().next().value.m))?.c,k=u.get(key(atom(t).values().next().value.m))?.c,c0=u.get('')?.c||Z;
     if(c&&c[0]>0n&&k&&k[0]<0n&&u.size===2+(u.has('')?1:0)&&[...of.values()].every(x=>[...x.m.values()].every(q=>!q[1]&&!q[2]&&q[0]>0&&Number.isInteger(q[0]))))out.push({p:1,k:qn(k),m:scale(of,c),by,plus:qc(c0,Z)>0?qd(c0,qn(k)):Z},{p:1,k:qn(k),m:scale(of,c),plus:qc(c0,Z)>0?qd(c0,qn(k)):Z});
     continue;
    }
    const of=[...u.values()].filter(x=>x.m.has(t));if(!of.length||of.some(x=>x.c[0]>0n||!W.plain(x.m)))continue;
    const rest=poly(terms(u).filter(([,m])=>!m.has(t)));if([...rest.values()].some(x=>[...x.m.values()].some(q=>q[1]||q[2]||!Number.isInteger(q[0])||q[0]<0)))continue;
    for(const x of of)if(x.m.size===1&&!x.m.get(t)[1]&&!x.m.get(t)[2])out.push({p:x.m.get(t)[0],k:qn(x.c),m:rest});
   }
   return out;
  }
  function last(v,T){const b=W.settle(strict(T));if(!b)return null;let r=zero;for(const [c,m] of terms(v)){const q=m.get(t)||[0,0,0],rest=poly([[c,mono([...m].filter(([n])=>n!==t))]]);if(q[2]||q[0]<0||q[1]<0||!Number.isInteger(q[1]))return null;const l=q[1]?W.settle(W.log(b)||zero):one;if(!l)return null;let y=mul(rest,W.power(b,q[0]));for(let i=0;i<q[1];i++)y=mul(y,l);r=add(r,y)}return r}
  // Each trip returns. So the loop ends there, unless it has no trip at all.
  if(!ends.length){const sure=T&&W.positive(T,p.facts)||s.k==='forever'||s.k==='while'&&test(s.e,fork(p)).every(x=>x[1]);T=sure?null:T||zero}
  // The state at the end.
  const waves=[...new Set(quits.flatMap(q=>q.wave.filter(w=>w.t===t&&w.hit).map(w=>w.k)))];
  const never=s.k==='forever'||!ends.length&&T===null||waves.some(k=>!ends.some(q=>q.wave.some(w=>w.t===t&&w.k===k&&w.hit))&&T&&W.prove(sub(T,con(k)),p.facts));
  for(const q of quits){   // a trip in the middle that returns
   const o=fork(p);o.facts=q.facts;o.value=q.value;const c=free(q.cost,q.facts),y=c&&W.settle(poly(terms(c).filter(([k,m])=>!(k[0]>0n&&m.has(t)))));
   pay(o,y||one);o.calls.push(...q.calls);outs.push(o);
  }
  if(ends.some(q=>q.calls.length)){
   if(!fixed||!constant(fixed)||ends.length>1||nums.some(()=>false))quit('calls in a loop');
   const k=Number(constant(fixed)[0]);if(k*ends[0].calls.length>64)quit('calls in a loop');
   for(let i=0;i<k;i++)for(const c of ends[0].calls)out.calls.push({...c,facts:ends[0].facts});
  }
  if(never)return [];
  // Nothing is known about how many trips there are, but each has its price.
  const free_=!T&&s.k==='while'&&ends.length?atom(W.fresh(0n)):null;if(free_)pay(out,free_);
  pay(out,one);out.reads=null;
  for(const n of nums){
   const x=marks.get(n),v=shape.get(n),low=W.low.get(x),y=W.fresh(low),a=atom(y);out.env.set(n,a);
   const at=(f,side)=>{   // the closed form at the last trip
    if(!f)return null;if(!names(f).has(t))return f;
    const g=[...f.values()];if(!T||g.some(u=>u.m.has(t)&&(u.m.get(t)[2]||u.m.get(t)[0]!==1||u.m.get(t)[1])))return null;
    const c=g.filter(u=>u.m.has(t)),safe=u=>(u.c[0]>0n)===(side>0);if(!c.every(u=>W.plain(u.m)&&(exact||safe(u))))return null;
    // There are T trips or up to one more. Each term takes the number that is right for its own sign.
    return add(zero,...g.map(u=>swap(poly([[u.c,u.m]]),t,safe(u)?T:add(T,one))));
   };
   const lo=at(v.lo,1),hi=at(v.hi,-1);if(lo)know(out,sub(a,lo));if(hi)know(out,sub(hi,a));
   if(tides.has(n)){const [up,down]=tides.get(n),d=sub(a,before.get(n));if(up)know(out,d);if(down)know(out,neg(d))}
   if(free_)for(const [f,side] of [[v.lo,1n],[v.hi,-1n]]){const z=f&&names(f).has(t)&&swap(f,t,free_);if(z)know(out,scale(sub(a,z),con_(side)))}
   if(loose){}
   else if(late.has(x)){W.bits.set(y,late.get(x));out.mem=heavier(out.mem,long(a,out))}
   else if(W.bits.has(x)&&T){const b=W.bits.get(x),u=[...b.values()].every(u=>!u.m.has(t)||u.c[0]>0n&&u.m.get(t)[0]===1&&!u.m.get(t)[1])&&swap(b,t,T),z=W.settle(b),r=u&&W.settle(u)||z&&last2(z,T);if(r)W.bits.set(y,r)}
   else if(v.lo&&[...v.lo.values()].some(u=>(u.m.get(t)?.[2]||0)>0)&&T){const b=W.settle(v.lo),l=b&&W.log(b),r=l&&names(l).has(t)&&W.settle(l)&&last2(W.settle(l),T);if(r)W.bits.set(y,r)}
  }
  for(let y of caps.values()){for(const n of nums)y=y&&swap(y,marks.get(n),out.env.get(n));if(y)know(out,y)}
  function last2(v,T){const r=last(poly(terms(v)),add(T,one));return r&&W.settle(r)}
  for(const n of nums){const v=out.env.get(n);if([...names(v)].some(y=>W.bits.has(y)))out.mem=heavier(out.mem,long(v,out))}
  for(const n of written)if(!marks.has(n)){const a=before.get(n);out.env.set(n,{len:a.len,cells:a.cells})}
  if(s.k==='while'){const q=fork(out);q.cost=zero;const r=test(s.e,q).filter(x=>!x[1]).map(x=>x[0]);if(!r.length)return [];return r.slice(0,8).map(x=>{x.cost=add(out.cost,x.cost);x.wave=out.wave;return x})}
  return [out];
 }
 const total_=x=>[...x.values()].reduce((s,t)=>s+(weight(t.m)===heavy(x)?qv(t.c):0),0);
 const report=[];
 function run(p){const outs=[];const left=block(fn.body,[p],outs);if(left.length)quit('no return');return outs}
 const first=()=>{const p={env:new Map(start),facts:(facts0||[]).slice(),cost:zero,mem:zero,calls:[],wave:[],value:null,reads:null};let ps=[p];// What a header asks about remainders is left out: then this is about more inputs, and samples() finds real ones.
  const rest=e=>{let y=false;every(e,x=>{if(x.k==='logic'||x.k==='binary'&&x.op==='%')y=true});return y};for(const r of fn.requires||[])if(!rest(r.e))ps=ps.flatMap(q=>test(r.e,q).filter(x=>x[1]).map(x=>x[0]));for(const q of ps)q.cost=zero;if(ps.length!==1)quit('require');return ps[0]};
 return {run,first,report,lowest,fork,long,check:test};
}

/* Inputs made backwards. If one way through a trip takes the numbers x to M*x, the trip
   can be undone: from a small start, each step makes numbers that need one trip more.
   For a chain of remainders these are neighbours such as 5, 8, 13, 21. A test c*x >= d that
   holds from some step on holds at all later ones once c*N^j has no negative part. */
function undo(W,entry,paths,given){
 const k=entry.length;if(!k||k>3)return null;
 for(const {to,facts} of paths){
  const row=y=>{const r=entry.map(()=>0n);let c=0n;for(const [q,m] of terms(y)){if(q[1]!==1n)return null;if(!m.size){c=q[0];continue}const i=entry.findIndex(([x])=>m.size===1&&m.has(x));if(i<0||m.get(entry[i][0])[0]!==1||m.get(entry[i][0])[1]||m.get(entry[i][0])[2])return null;r[i]=q[0]}return {r,c}};
  const M=to.map(y=>y instanceof Map?row(y):null);if(M.some(r=>!r||r.c))continue;
  const N=inverted(M.map(r=>r.r));if(!N||N.flat().some(v=>v<0n))continue;
  const back=new Map(entry.map(([x,a])=>[a,x])),early=given.map(f=>{let y=f;for(const [a,x] of back)y=y&&swap(y,a,atom(x));return y}),tests=facts.map(row),before=early.map(y=>y&&row(y));
  if(tests.some(x=>!x)||before.some(x=>!x))continue;
  const by=(r,A)=>A[0].map((_,j)=>r.reduce((s,v,i)=>s+v*A[i][j],0n)),dot=(r,v)=>r.reduce((s,x,i)=>s+x*v[i],0n),next=v=>N.map(r=>dot(r,v));
  const small=[1n,2n,3n],seeds=k===1?small.map(a=>[a]):k===2?small.flatMap(a=>small.map(b=>[a,b])):small.flatMap(a=>small.flatMap(b=>small.map(c=>[a,b,c])));
  for(const v0 of seeds){
   // Every number of the chain is at least as large as before, and from step j on each test is a sum without minus.
   const v1=next(v0);if(!v1.every((x,i)=>x>=v0[i])||v1.every((x,i)=>x===v0[i]))continue;
   const always=({r,c},skip)=>{let v=v1,q=r;for(let j=1;j<=12;j++){if(j>skip&&dot(r,v)+c<0n)return false;if(j>skip&&q.every(x=>x>=0n))return true;q=by(q,N);v=next(v)}return false};
   if(!tests.every(x=>always(x,0))||!before.every(x=>always(x,8)))continue;
   const K=Math.max(...N.map(r=>Number(r.reduce((s,x)=>s+x,0n))));if(K<2)continue;
   W.made={names:entry.map(e=>e[1]),v0,N};
   // The numbers grow to at most K times as much, so x <= 3 * K^steps.
   return scale(add(...entry.map(([,a])=>add(atom(a,[0,1,0]),con(-3n)))),qdown(1/(k*Math.log2(K))));
  }
 }
 return null;
}
function inverted(M){
 const n=M.length,A=M.map((r,i)=>[...r.map(v=>[v,1n]),...M.map((_,j)=>i===j?I:Z)]);
 for(let i=0;i<n;i++){const p=A.findIndex((r,j)=>j>=i&&r[i][0]);if(p<0)return null;[A[i],A[p]]=[A[p],A[i]];const v=A[i][i];A[i]=A[i].map(x=>qd(x,v));for(let j=0;j<n;j++)if(j!==i&&A[j][i][0]){const f=A[j][i];A[j]=A[j].map((x,c)=>qa(x,qn(qm(f,A[i][c]))))}}
 const N=A.map(r=>r.slice(n));return N.flat().some(v=>v[1]!==1n)?null:N.map(r=>r.map(v=>v[0]));
}

/* ---- Calls of a function to itself ----
   T(g) >= C(g) + T(g1) + T(g2) + ... for a size g that is one input, or a difference of
   two, from some size on. xs are the arguments of the first call. */
function recursion(W0,fn,find,xs,facts,o={}){
 const ints=fn.params.map((p,i)=>[p,i]).filter(([p])=>p.type==='int');
 // An input that every call hands on as it is has nothing to do with how deep they go.
 const same_=new Set(ints.map(([,i])=>i));every(fn.body,e=>{const a=e.k==='call'&&e.name===fn.name?e.args:e.k==='recur'?e.e.args:null;if(a)a.forEach((x,i)=>{if(x.k!=='name'||x.name!==fn.params[i].name)same_.delete(i)})});
 const sizes=[...ints.map(([,i])=>[i,-1]),...ints.flatMap(([,i])=>ints.filter(([,j])=>j!==i).map(([,j])=>[i,j]))].filter(([i,j])=>!same_.has(i)||j>=0&&!same_.has(j));let best=null;
 // All numbers that change, which stand for the smallest of them.
 if(ints.length-same_.size>1&&!o.apex)sizes.push([ints.find(([,i])=>!same_.has(i))[1],-2]);
 for(const G of [8n,64n])for(const [x,y] of sizes){
  if(o.apex&&(fn.params[x].name!==o.apex.size||(y<0?undefined:fn.params[y].name)!==o.apex.less)||o.held?.k&&fn.params[x].name===o.held.name)continue;
  if(y===-2&&!ints.every(([,i])=>same_.has(i)||xs[i] instanceof Map&&W0.prove(sub(xs[i],xs[x]),facts)))continue;
  const g0=y<0?xs[x]:sub(xs[x],xs[y]);if(!(g0 instanceof Map)||!W0.prove(sub(g0,con(G)),facts))continue;
  let r=null;try{r=level(W0,fn,find,x,y,G,g0,xs,facts,o,y===-2?ints.map(([,i])=>i).filter(i=>!same_.has(i)):null)}catch(e){if(!(e instanceof Open))throw e;if(W0.left<=0)throw e}
  if(r&&(!best||heavy(r.time)>heavy(best.time)||heavy(r.time)===heavy(best.time)&&heavy(r.space)>heavy(best.space)))best=r;
 }
 return best;
}
/* What the calls of a run keep: o.held is a test about the inputs that is true for this
   run, and it counts only the calls for which it is true again. o.apex says that one number
   less c is a multiple of every number up to g, and of g^2 or more. */
function level(W0,fn,find,x,y,G,g0,xs,facts0,o={},group=null){
 const S0=W0.settle(g0);if(!S0)return null;
 const g='g',before=W0.left,W=new World(Math.min(W0.left,12000));W.low.set(g,G);W.sizes=W0.sizes.map(()=>'s').slice(0,1);W.low.set('s',1n);
 const logs=()=>mono(W0.sizes.map(n=>[n,[0,-1,0]]));   // s stands for the length of a word
 try{
 const setup=(result,sign)=>{
  const start=new Map();fn.params.forEach((p,i)=>{
   if(i===x)return;
   if(p.type!=='int'){start.set(p.name,{len:atom(W.fresh(0n)),cells:p.cells?.domain});return}
   const lo=p.floor??p.domain?.[0];start.set(p.name,atom(W.fresh(lo!=null&&lo>=0n?lo:undefined)))});
  const {apex,held}=o,facts=[],H=atom('H');
  if(held?.k)start.set(held.name,add(scale(atom(W.fresh(0n)),[held.k,1n]),con(held.r)));
  start.set(fn.params[x].name,y<0?atom(g):add(atom(g),start.get(fn.params[y].name)));
  if(group)for(const i of group)start.set(fn.params[i].name,add(atom(g),atom(W.fresh(0n))));
  if(apex){
   const top=add(H,con(apex.c)),q=fn.params.findIndex(p=>p.name===apex.name);W.low.set('H',1n);W.apex={of:'H',to:atom(g)};facts.push(sub(H,mul(atom(g),atom(g))),sub(H,scale(atom(g),[2n,1n])));
   start.set(apex.name,top);if(q===x)start.set(fn.params[y].name,sub(top,atom(g)));if(q===y)start.set(fn.params[x].name,add(top,atom(g)));
  }
  const f=follow(W,fn,find,start,facts,{result,sign});let outs,ps=[f.first()];if(held)ps=f.check(held.e,ps[0]).filter(r=>r[1]===held.yes).map(r=>r[0]);
  outs=ps.flatMap(p=>(p.cost=zero,f.run(p)));if(!outs.length)quit('no end');
  // The calls that keep it.
  const keeps=(c,q)=>{
   const facts=c.facts||q.facts;
   if(apex){const v=c.xs[fn.params.findIndex(p=>p.name===apex.name)],r=v instanceof Map&&sub(v,con(apex.c)),d=y<0?c.xs[x]:c.xs[x] instanceof Map&&c.xs[y] instanceof Map&&sub(c.xs[x],c.xs[y]);if(!r||!d||![...r.values()].every(u=>u.c[1]===1n&&u.m.has('H')&&[...u.m.values()].every(p=>!p[1]&&!p[2]&&p[0]>0&&Number.isInteger(p[0])))||!W.prove(sub(r,H),facts)||!W.prove(sub(atom(g),d),facts))return false}
   if(held){const p={...f.fork(q),facts:facts.slice(),env:new Map(fn.params.map((p,i)=>[p.name,c.xs[i]])),reads:null};let r;try{r=f.check(held.e,p)}catch(e){if(!(e instanceof Open))throw e;return false}if(!r.length||r.some(x=>x[1]!==held.yes))return false}
   return true;
  };
  if(apex||held)for(const q of outs)for(const c of q.calls)c.lost=!keeps(c,q);
  return {f,outs};
 };
 const only=n=>n===g||n==='s';
 const calls=q=>q.calls.map(c=>{
  if(c.lost)return {tail:c.tail};
  if(group){   // the smallest of them is at least the smallest of these
   const rs=group.map(i=>c.xs[i] instanceof Map&&W.under(c.xs[i],c.facts||q.facts,only)),k=r=>r&&(r.get(key(atom(g).values().next().value.m))?.c||Z),d=rs.map(r=>r&&constant(sub(r,scale(atom(g),k(r)))));
   if(!rs.every(Boolean)||!d.every(Boolean)||!rs.every(r=>qc(k(r),k(rs[0]))===0)||k(rs[0])[0]<=0n)return {tail:c.tail};return {tail:c.tail,a:k(rs[0]),d:d.reduce((s,v)=>qc(v,s)<0?v:s)};
  }
  const a=c.xs[x],b=y<0?null:c.xs[y];if(!(a instanceof Map)||y>=0&&!(b instanceof Map))return {tail:c.tail};const v=b?sub(a,b):a,r=W.under(v,c.facts||q.facts,only);
  if(!r)return {v,tail:c.tail};const k=r.get(key(atom(g).values().next().value.m)),rest=k?sub(r,scale(atom(g),k.c)):r,d=constant(rest);
  return {v,tail:c.tail,...k&&k.c[0]>0n&&d?{a:k.c,d}:{}};
 });
 const {f,outs}=setup(null,0n);
 // What each run does itself, and the sizes that its calls get.
 const ways=outs.map(q=>({c:W.settle(W.under(q.cost,q.facts,only)||one)||one,calls:calls(q),q}));
 // The first size may be known to be larger than the smallest one that this holds for.
 const from=W0.prove(sub(g0,con(64n)),facts0)?64n:G,answers=(W.low.set(g,from),ways.map(w=>solve(w.c,w.calls,w.q)));
 function solve(C,cs,q,seed=1n){   // {time, depth} as polynomials of g
  const good=cs.filter(c=>c.a),adds=good.filter(c=>qc(c.a,I)===0&&c.d[0]<0n),halves=good.filter(c=>qc(c.a,I)<0);const res=[],deep=[];
  if(good.some(c=>qc(c.a,I)>0||qc(c.a,I)===0&&c.d[0]>=0n))return null;   // never ends
  const n=atom(g),top=[...C.values()].filter(t=>!t.m.get(g)?.[2]).sort((p,q)=>weight(q.m)-weight(p.m))[0],a=top?.m.get(g)?.[0]||0;
  res.push(C);
  if(adds.length){
   const D=adds.map(c=>-qv(c.d)),d=Math.min(...D),slow=adds.find(c=>-qv(c.d)===d),t='@l',L=scale(sub(n,con(G)),qd(I,qn(slow.d)));W.low.set(t,0n);
   // One call after another: at level t the size is g - d*t or more.
   const at=poly([...C.values()].flatMap(u=>{const y=swap(poly([[u.c,mono([...u.m].map(([k,p])=>[k,k===g?[p[0],0,0]:p]))]]),g,add(n,scale(atom(t),slow.d)));return y&&u.m.get(g)?.[2]===undefined||y?terms(y):[]}));
   const s=series(W,at,t,L,true),v=s&&W.settle(s);if(v)res.push(v);
   // The first half of the levels have at least half of the size.
   if(top&&top.m.get(g)?.[1]>0&&from>=4n*G){const [p,b]=top.m.get(g),l=W.settle(sub(W.log(n),one)),others=mono([...top.m].filter(([k])=>k!==g));if(l&&p>=0){let y=mul(poly([[qm(top.c,qdown(Math.pow(.5,p))),joined(others,new Map([[g,[p,0,0]]]))]]),scale(n,qd(Q(1n,2n),qn(slow.d))));for(let i=0;i<b;i++)y=mul(y,l);res.push(y)}}
   const l=W.settle(L);if(l){res.push(l);if(!slow.tail)deep.push(l)}
   if(adds.length>1){   // sum of r^-d = 1
    let lo=1,hi=adds.length+1;for(let i=0;i<200;i++){const r=(lo+hi)/2;if(D.reduce((s,d)=>s+Math.pow(r,-d),0)>1)lo=r;else hi=r}
    const e=Math.log2(lo),m=Math.max(...D)+Number(G);res.push(poly([[qdown(Math.pow(2,-e*m)),mono([[g,[0,0,e]]])]]));
   }
  }
  const split=(H,rate)=>{const l=W.settle(sub(W.log(n),con(Q(BigInt(Math.ceil(Math.log2(H)*1024)),1024n))));return l&&W.settle(scale(l,qdown(1/rate)))};
  if(halves.length){
   const k=Math.max(...halves.map(c=>1/qv(c.a))),B=halves.length,loss=Math.max(0,...halves.map(c=>-qv(c.d))),s=loss*k/(k-1),H=Number(G)+s,p=Math.log(B)/Math.log(k),L=split(H,Math.log2(k));
   if(L){if(!halves.every(c=>c.tail))deep.push(L);res.push(L)}
   if(B>1)res.push(poly([[qdown(Math.pow(H,-p)/B),mono([[g,[p,0,0]]])]]));
   if(L&&Math.abs(p-a)<1e-9&&top){const c=qdown(Math.pow(Number(G)/H,a));res.push(mul(mul(poly([[qm(top.c,c),mono([...top.m].map(([k,q])=>[k,k===g?[q[0],0,0]:q]))]]),L),one))}
  }
  // Two calls that share all of g, in any way.
  for(let i=0;i<cs.length;i++)for(let j=i+1;j<cs.length;j++)if(cs[i].v&&cs[j].v){
   const r=W.under(add(cs[i].v,cs[j].v),q.facts,only),d=r&&constant(sub(r,n));if(!d)continue;
   const s=Math.max(0,-qv(d)),H=Number(G)+s;res.push(scale(n,qdown(1/H)));
   const L=split(H,1);if(L)deep.push(L);if(L&&a>=1&&top)res.push(mul(poly([[qm(top.c,qdown(Number(G)/H)),mono([[g,[1,0,0]],...[...top.m].filter(([k])=>k!==g)])]]),L));
  }
  const pick=l=>l.length?l.reduce((x,y)=>heavy(y)>heavy(x)?y:x):null;return {time:pick(res),depth:pick(deep)};
 }
 if(answers.some(a=>!a?.time))return null;
 const all=(k,zero_)=>answers.map(a=>a[k]).reduce((x,y)=>x&&y?W.lesser(x,y):zero_);
 let time=all('time',one),depth=all('depth',null),space=depth?mul(depth,con(BigInt(1+fn.params.length))):zero,result=null;
 // What it returns: a sum of what the calls return and a rest, or a product with one of them.
 if(!fn.fields&&outs.every(q=>q.value instanceof Map)){
  const rs=outs.map(q=>{
   const mine=q.calls.map(c=>[...names(c.r)][0]);let rest=q.value;const cs=[];const part=calls(q);let product_=null;
   mine.forEach((n,i)=>{const u=rest.get(key(atom(n).values().next().value.m));if(u&&u.c[0]>0n){for(let j=0n;j<u.c[0]/u.c[1]&&j<9n;j++)cs.push(part[i]);rest=sub(rest,scale(atom(n),u.c))}});
   if(q.calls.length===1&&q.value.size===1){const [u]=q.value.values(),r=mine[0];if(u.m.get(r)?.[0]===1&&u.m.size>1)product_=poly([[u.c,mono([...u.m].filter(([n])=>n!==r))]])}
   const low=W.under(rest,q.facts,only),z=low&&W.settle(low);return {z,cs,q,product:product_,part};
  });
  if(rs.every(r=>r.z&&!r.product)){const a=rs.map(r=>solve(r.z,r.cs,r.q));const c=a.map(v=>v?.time||zero).reduce((x,y)=>W.lesser(x,y));if(c.size&&![...c.values()].some(t=>t.m.has('s')))result=c}
  // x * f(x - d): the digits add up, and so does the work on them.
  if(rs.length===1&&rs[0].product&&rs[0].part[0]?.a&&qc(rs[0].part[0].a,I)===0&&rs[0].part[0].d[0]<0n){
   const Y=W.settle(W.under(rs[0].product,rs[0].q.facts,only)||zero),l=Y&&Y.size&&W.log(Y),d=rs[0].part[0].d;
   if(l&&W.settle(l)){
    // At least half of the levels have at least half of the size.
    const u=W.settle(l),half=add(...terms(u).map(([c,m])=>poly([[c,m]]))),levels=scale(sub(atom(g),con(2n*G)),qd(I,qm(Q(2n),qn(d))));
    const b=W.settle(mul(levels,W.settle(add(half,con(-1n)))||zero));
    if(b&&b.size){
     const r=W.fresh(1n);W.bits.set(r,W.settle(poly(terms(b).map(([c,m])=>[qm(c,Q(1n,2n)),m])))||b);
     W.low.set(g,G);const again_=setup(()=>atom(r),1n),w=again_.outs.map(q=>({c:W.settle(W.under(q.cost,q.facts,only)||one)||one,calls:calls(q),q})),t=(W.low.set(g,from),w.map(v=>solve(v.c,v.calls,v.q)?.time));
     // The size at the next level is a little smaller, so only half of the digits are counted.
     if(t.every(Boolean)){const c=t.reduce((x,y)=>W.lesser(x,y));if(heavy(c)>heavy(time))time=c}
    }
   }
  }
 }
 // Back to the inputs of the first call.
 const back=z=>{
  if(!z)return null;const v=W.settle(z);if(!v)return null;let out=zero;
  for(const [c,m] of terms(v)){
   let r=poly([[c,none]]);const p=m.get(g)||[0,0,0],word=m.get('s');if(word)r=mul(r,poly([[I,mono([...logs()].map(([n,q])=>[n,q.map(v=>v*-word[1])]))]]));
   if(p[0])r=mul(r,W0.power(S0,p[0]));
   if(p[1]){const l=W0.settle(W0.log(S0)||zero);if(!l||!l.size)return null;for(let i=0;i<p[1];i++)r=mul(r,l)}
   if(p[2])for(const [d,k] of terms(g0)){if(!k.size){r=scale(r,qdown(Math.pow(2,p[2]*qv(d))));continue}const [[n,q]]=k;if(k.size>1||q[0]!==1||q[1]||q[2])return null;r=mul(r,atom(n,[0,0,p[2]*qv(d)]))}
   out=add(out,r);
  }
  return W0.settle(out);
 };
 const T=back(time);if(!T)return null;
 return {time:T,space:back(space)||zero,result:back(result)};
 }finally{W0.left=before-(Math.min(before,12000)-Math.max(0,W.left))}
}

/* How often does a loop run, at most? env has the numbers and arrays at its start: a value,
   or null with the fact that it is not negative. cost.js uses this for roots. */
function count(s,env){
 const W=new World(8000),start=new Map();W.sizes=[];
 for(const [n,v] of env){
  if(v.list!==undefined){start.set(n,{len:v.list===null?atom(W.fresh(0n)):con(v.list)});continue}
  if(v.is!==undefined){start.set(n,con(v.is));continue}
  if(v.up)W.low.set(n,0n);start.set(n,atom(v.same||n));   // the same number as an input
 }
 let r=[];const f=follow(W,{name:'',params:[],body:[s]},()=>null,start,[],{upper:x=>{r=x}});
 try{f.run(f.first())}catch(e){if(!(e instanceof Open))throw e}
 return r.map(function one_({p,k,m,by,plus,beat,sum,half,past,c,d:more}){
  if(past)return {kind:'past',of_:m,way:past,c,d:more};
  if(sum)return {kind:'sum',of:sum.map(one_)};   // as whole numbers: k * t^p <= c + a1*x1 + ...
  let d=1n;for(const [c] of terms(m))d=d*c[1]/gcd(d,c[1]);d=d*k[1]/gcd(d,k[1]);const w=c=>c[0]*(d/c[1]);
  return {kind:beat?'beat':half?'half':'root',beat,p,k:w(k),...by?{by}:{},...plus?{plus:(plus[0]+plus[1]-1n)/plus[1]}:{},m:{c:w(m.get('')?.c||Z),t:terms(m).filter(([,m])=>m.size).map(([c,m])=>[[...m].flatMap(([n,q])=>Array(q[0]).fill(n)).join(' * '),w(c)])}};
 });
}
/* ---- Families ---- */
const show=x=>{const C=Of();return C.show(formula(x))};
// For cost.js: the same terms, with whole factors.
function formula(x){const C=Of();return C.formula([...x.values()].filter(t=>t.c[0]>0n).map(t=>[1n,C.mono([...t.m])]))}
/* What the elements are, for each list. With several lists they can differ. */
const like_=(like,i,n)=>({first:i?'ones':'zeros',rest:i?'zeros':'ones',last:i===n-1?'last':'zeros',last0:i?'zeros':'last'}[like]||like);
const lists_=(f,decl)=>f.params.filter(p=>decl(p).t!=='int').map(p=>p.name);
const cell=(like,j,n)=>like==='zeros'?0:like==='ones'?1:like==='last'?Number(j===n-1):like==='rising'?j:like==='falling'?n-j:null;
function family(f,decl,{gap,prime,like,first=1,choice,low:least_=64n,equal,fix,apex,residue}={}){
 const W=new World(),start=new Map(),words=[],facts=[];let lists=0;W.sizes=[];if(like==='large'&&f.params.some(p=>decl(p).t==='int'))return null;if(choice)W.choice=new Map(choice);
 const put=(n,low)=>{W.low.set(n,low);W.fixed.add(n);W.sizes.push(n);return atom(n)};
 for(const p of f.params){
  const d=decl(p);
  if(d.t!=='int'){
   const cap=BigInt(d.exact??d.cap??64),n='len('+p.name+')',low=d.exact?cap:cap<2n*least_?cap>1n?cap/2n:1n:least_,big='largest('+p.name+')',len=d.exact?con(BigInt(d.exact)):put(n,low);if(!d.exact)words.push(n+' >= '+low);
   const cells=d.t.startsWith('text')?[0n,255n]:d.cells,all_=lists_(f,decl),own=like_(like,all_.indexOf(p.name),all_.length),flat_=['zeros','ones','last'].includes(own);if(like&&(own!=='ones'&&cells?.[0]>0n||cells?.[1]!=null&&(own!=='zeros'&&cells[1]<1n||!flat_&&cells[1]<cap)))return null;if(d.exact&&own==='last')return null;if(like==='large'&&(d.exact||cells?.[1]!=null||lists++))return null;
   if(like==='large'){W.sizes=[big];facts.push(sub(atom(big),len));words.push('every element is '+big+' >= '+n)}else if(!flat_)W.sizes.push(big);W.low.set(big,like==='large'?64n:1n);
   start.set(p.name,{len,cells,like:own,input:p.name});continue;
  }
  if(gap&&p.name===gap[0])continue;
  const lo=d.lo??null,hi=d.hi??null;
  if(first<0&&p===f.params.find(p=>decl(p).t==='int')){if(lo!==null&&lo>-64n)return null;put(p.name,64n);start.set(p.name,neg(atom(p.name)));words.push(p.name+' <= -64');continue}
  if(fix&&p.name===fix[0]){const v=fix[1];if(lo!==null&&v<lo||hi!==null&&v>hi)return null;start.set(p.name,con(v));words.push(p.name+' == '+v);continue}
  if(equal&&p.name!==equal){start.set(p.name,atom(equal));words.push(p.name+' == '+equal);continue}
  let low=gap&&p.name===gap[1]?1n:least_;if(lo!==null&&lo>low)low=lo;if(hi!==null&&hi<2n*low)low=hi>1n?hi/2n:1n;
  if(hi!==null&&hi<=0n){start.set(p.name,atom(W.fresh()));continue}
  put(p.name,low);start.set(p.name,atom(p.name));
  words.push(p.name+' >= '+low);
 }
 if(gap){const n=gap[0]+' - '+gap[1];put(n,least_);start.set(gap[0],add(atom(gap[1]),atom(n)));words.push(n+' >= '+least_)}
 if(apex)words.push((apex.c?apex.name+(apex.c>0n?' - '+apex.c:' + '+-apex.c):apex.name)+' is a multiple of every number up to '+(apex.less?apex.size+' - '+apex.less:apex.size)+' and at least its square');
 if(residue){W.residue=residue;words.push(residue.name+' % '+residue.M+' == '+residue.r)}
 if(prime){W.prime=prime;words.push(prime+' is prime')}
 if(like&&f.params.some(p=>decl(p).t!=='int'))words.push({zeros:'every element is 0',rising:'the elements are 0, 1, 2, ...',falling:'the elements fall from the length to 1',ones:'every element is 1'}[like]||'');
 const all_=lists_(f,decl);
 if(like==='first'||like==='rest'){const [a,b]=like==='first'?[0,1]:[1,0];words.push('every element of '+all_[0]+' is '+a+' and every other element is '+b)}
 if(like==='last'||like==='last0'){
  const x=like==='last'?all_.at(-1):all_[0],y=like==='last'?all_[0]:all_[1],L=n=>start.get(n).len;if(!all_[1])return null;facts.push(sub(L(y),scale(L(x),[2n,1n])));if(L(y).size===1&&L(x).size===1&&names(L(x)).size)W.half=['len('+x+')','len('+y+')'];
  words.push('every element is 0 but the last one of '+x+', which is 1','len('+y+') >= 2 * len('+x+')');
 }
 for(let i=words.length;i--;)if(!words[i])words.splice(i,1);
 return {W,start,words,facts};
}
const recursive=f=>{let y=false;every(f.body,x=>{if(x.k==='call'&&x.name===f.name||x.k==='recur')y=true});return y};
// A bold look may end with nothing where a careful one ends with a little.
function attempt(f,find,decl,o={},used=()=>{}){
 const r=attempt_(f,find,decl,o,used);if(o.careful||recursive(f)||r&&heavy(r.time)>0)return r;
 const s=attempt_(f,find,decl,{...o,careful:true},used);return s&&(!r||heavy(s.time)>heavy(r.time))?s:r;
}
function attempt_(f,find,decl,o,used){
 const F=family(f,decl,o);if(!F)return null;const {W,start,words,facts}=F;
 try{
  if(recursive(f)){
   const xs=f.params.map(p=>start.get(p.name)),r=recursion(W,f,find,xs,facts,o);for(const e of o.said||[])words.push(said(e.e,e.yes));return r&&{...r,words,family:o,open:new Map(),report:[]};
  }
  W.bold=!o.careful;W.free=o.free;
  const run=follow(W,f,find,start,facts,{choices:true,chain:o.chain}),p=run.first(),outs=run.run(p);if(!outs.length)return null;
  const known=n=>W.fixed.has(n)&&n[0]!=='?',end=(x,q,k)=>W.settle(W.under(x,q.facts,known)||zero)||(k==='cost'?one:zero),all=k=>outs.map(q=>end(q[k],q,k)).reduce((x,y)=>W.lesser(x,y));
  for(const e of o.said||[])words.push(said(e.e,e.yes));if(o.chain){if(!W.made)return null;words.push('the inputs are built backwards, so that every trip undoes one step')}
  return {time:all('cost'),space:all('mem'),words,family:o,open:W.open,report:run.report,made:W.made};
 }catch(e){if(!(e instanceof Open))throw e;if(process_.why)console.log('   ',words.join(', '),e.message);return null}finally{used(40000-W.left)}
}
const process_={why:node&&!!process.env.WHYLEAST};
function said(e,yes=true){
 const op=e.op;if(e.k==='num')return String(e.v);if(e.k==='name')return e.name;if(e.k!=='binary')return '...';
 return said(e.a)+' '+(yes?op:inverse[op])+' '+said(e.b);
}
// The value of a test about the inputs, or null.
function truth(e,at){
 if(e.k==='num')return BigInt(e.v);if(e.k==='name')return at(e.name);if(e.k==='logic'){const a=truth(e.a,at),b=truth(e.b,at);return a===null||b===null?null:e.op==='and'?a&&b:a||b}if(e.k!=='binary')return null;
 const a=truth(e.a,at),b=truth(e.b,at);if(a===null||b===null)return null;if('/%'.includes(e.op)&&!b)return null;
 const r={'+':()=>a+b,'-':()=>a-b,'*':()=>a*b,'/':()=>a/b,'%':()=>a%b,'<':()=>a<b,'<=':()=>a<=b,'>':()=>a>b,'>=':()=>a>=b,'==':()=>a===b,'!=':()=>a!==b}[e.op];return r?r():null;
}
// Tests of a recursive function about its inputs. A remainder is kept as a number of its own.
function keeps(f,ints){
 const out=[],seen=new Set(),put=h=>{const k=said(h.e,h.yes);if(!seen.has(k)&&out.length<12){seen.add(k);out.push(h)}},pure=e=>{let ok=true;every(e,x=>{if(x.k&&!(x.k==='num'||x.k==='name'&&ints.includes(x.name)||x.k==='binary'))ok=false});return ok};
 every(f.body,e=>{
  if(e.k!=='binary')return;
  if(e.op==='%'&&e.a.k==='name'&&ints.includes(e.a.name)&&e.b.k==='num'&&BigInt(e.b.v)>1n&&BigInt(e.b.v)<9n)for(let r=0n;r<BigInt(e.b.v);r++)put({name:e.a.name,k:BigInt(e.b.v),r,yes:true,e:{k:'binary',op:'==',line:0,a:e,b:{k:'num',v:r}}});
  else if(inverse[e.op]&&pure(e)&&e.a.k!=='binary')for(const yes of [true,false])put({name:null,yes,e});
 });
 return out;
}
const divides=f=>{const out=new Set(),is=new Map(f.params.map(p=>[p.name,p.name]));every(f.body,s=>{if((s.k==='var'||s.k==='let')&&s.e.k==='name'&&is.has(s.e.name))is.set(s.name,is.get(s.e.name))});every(f.body,e=>{if(e.k==='binary'&&e.op==='%'&&e.a.k==='name')out.add(is.get(e.a.name)??e.a.name)});return out};
/* The best limits from below: first for all large inputs, then for the slowest ones that
   are found. fits(kind, x) gives the terms of the limit from above that x does not reach. Each
   term can have its own family. */
function search(f,find,decl,fits=()=>['']){
 const kinds=['time','space'],left_={},done=()=>kinds.every(k=>left_[k]&&!left_[k].length);
 const ints=f.params.filter(p=>decl(p).t==='int').map(p=>p.name),lists=f.params.some(p=>decl(p).t!=='int'),out=[];let left=40,effort=200000;
 const go=o=>{if(left--<0||effort<0)return null;const r=attempt(f,find,decl,o,n=>effort-=n);if(r&&real(f,decl,r)){out.push(r);r.miss={};for(const k of kinds){const m=r.miss[k]=fits(k,r[k]);left_[k]=left_[k]?left_[k].filter(x=>m.includes(x)):m}return r}return null};
 const pairs=ints.length>1&&ints.length<5?ints.flatMap(a=>ints.filter(b=>b!==a).map(b=>[a,b])):[];
 const best=k=>out.find(r=>!r.miss[k].length)||out.reduce((x,y)=>!x||heavy(y[k])>heavy(x[k])?y:x,null);
 // Different families for different terms, if together they reach them all.
 const parts=k=>{const b=best(k),list=[b];if(left_[k].length)return list;let m=b.miss[k];while(m.length){const r=out.reduce((x,y)=>m.filter(t=>y.miss[k].includes(t)).length<m.filter(t=>x.miss[k].includes(t)).length?y:x);list.push(r);m=m.filter(t=>r.miss[k].includes(t))}return list};
 const finish=()=>out.length?{every:out[0].family.plain?out[0]:null,time:best('time'),space:best('space'),parts:{time:parts('time'),space:parts('space')},reached:{time:!left_.time.length,space:!left_.space.length}}:null;
 const base=go({plain:true});if(base&&done(base))return finish();
 const open=[[{},base||{}]];
 for(const gap of pairs){const r=go({gap});if(r){if(done(r))return finish();open.push([{gap},r])}}
 // What the calls of a function keep: a test that stays true, or one end that every size divides.
 if(recursive(f)&&ints.length>1){
  for(const held of keeps(f,ints)){const said=[{e:held.e,yes:held.yes}];for(const o of [{},...pairs.map(gap=>({gap}))]){if(o.gap?.includes(held.name)&&held.k)continue;const r=go({...o,held,said});if(r&&done(r))return finish()}}
  let mod=false;every(f.body,e=>{if(e.k==='binary'&&e.op==='%')mod=true});
  if(mod)for(const c of [0n,1n,-1n])for(const [size,less] of pairs)for(const name of [size,less]){const r=go({gap:[size,less],apex:{size,less,name,c}});if(r&&done(r))return finish()}
  if(mod)for(const c of [0n,1n,-1n])for(const [size,name] of pairs){const r=go({apex:{size,name,c}});if(r&&done(r))return finish()}
 }
 for(const s of f.body)if(s.k==='while'){const k=Known.settle(s)?.steady;if(k&&k.side>0n)for(const name of ints){const r=go({residue:{name,M:k.M,r:k.r}});if(r&&done(r))return finish()}}
 for(const n of divides(f))if(ints.includes(n)){const r=go({prime:n});if(r&&done(r))return finish()}
 for(let i=0;i<open.length&&i<12;i++){const [o,r]=open[i];if((o.said||[]).length>2)continue;for(const [id,e] of r.open||[])for(const yes of [true,false]){const n={...o,choice:[...(o.choice||[]),[id,yes]],said:[...(o.said||[]),{e,yes}]},s=go(n);if(s){if(done(s))return finish();open.push([n,s])}}}
 if(lists)for(const like of ['zeros','ones',...lists_(f,decl).length>1?['first','rest','last','last0']:[],'rising','falling','large']){const r=go({like});if(r&&done(r))return finish();for(const gap of pairs.slice(0,2)){const r=go({like,gap});if(r&&done(r))return finish()}}
 {const r=go({chain:true});if(r&&done(r))return finish()}
 if(ints.length){const r=go({first:-1});if(r&&done(r))return finish()}
 for(const low of [1n<<16n,1n<<40n])for(const [o] of open.slice(0,4)){const r=go({...o,plain:o.gap||o.said?undefined:true,low});if(r&&done(r))return finish()}
 if(ints.length>1&&ints.length<5&&!lists)for(const equal of ints){const r=go({equal});if(r&&done(r))return finish()}
 // One input small and the other large: the shortest steps, or a remainder of one.
 if(ints.length>1&&ints.length<5)for(const n of ints)for(const v of [1n,-1n,2n]){const r=go({fix:[n,v]});if(r&&done(r))return finish()}
 return finish();
}
const prime=n=>{if(n<2n)return false;for(let i=2n;i*i<=n;i++)if(n%i===0n)return false;return true};
const multiple=g=>{let m=1n;for(let i=2n;i<=g;i++)m=m*i/gcd(m,i);return m};
/* Inputs of a family, from small to large. A family that turns out to be empty says nothing. */
/* while not is_prime(k): k += 1. Is the test false for every prime k from 64 up? Then the loop
   ends at a prime at the latest, and there is one between m and 2m for every m (bertrand in Primes.lean). */
const hunts=new WeakMap();
function hunt(s,find){
 if(hunts.has(s))return hunts.get(s);hunts.set(s,null);
 if(s.k!=='while'||s.parallel)return null;let call=false;every(s.e,e=>{if(e.k==='call')call=true});if(!call)return null;
 for(const y of s.body)if(y.k==='set'&&y.e.k==='binary'&&y.e.op==='+'&&y.e.a.k==='name'&&y.e.a.name===y.name&&y.e.b.k==='num'&&y.e.b.v===1n){
  const k=y.name;if(writes(s.body.filter(x=>x!==y)).has(k))continue;let other=false;every(s.e,e=>{if(e.k==='name'&&e.name!==k||e.k==='index')other=true});if(other)continue;
  const W=new World(),n='k';W.sizes=[n];W.low.set(n,64n);W.fixed.add(n);W.prime=n;
  try{let left=false;const f=follow(W,{name:'',params:[],body:[]},find,new Map([[k,atom(n)]]),[],{}),p=f.first();if(!f.check(s.e,p).some(x=>x[1])){hunts.set(s,k);return k}}catch(e){if(!(e instanceof Open))throw e}
 }
 return null;
}
function samples(f,decl,r,limit=1<<14){
 const o=r.family,out=[];
 if(r.made){let v=r.made.v0;for(let i=0;i<60;i++){v=r.made.N.map(q=>q.reduce((s,x,j)=>s+x*v[j],0n));const at=n=>r.made.names.includes(n)?v[r.made.names.indexOf(n)]:64n;if(i>8)out.push(f.params.map(p=>decl(p).t==='int'?at(p.name):[0n]))}return out}
 const base=Number(o.low||64n);
 for(let s=base;s<=limit*base/64;s*=2)for(let i=0,hit=0;i<90&&hit<2;i++){
  const ints=new Map(),v=BigInt(s+i);let k=0;
  for(const p of f.params){const d=decl(p);if(d.t!=='int')continue;let x=v+BigInt(k?(i*7*k)%11:0);if(o.first<0&&!k)x=-x;if(d.hi!==null&&x>d.hi)x=d.hi-BigInt(i%5);if(d.lo!==null&&x<d.lo)x=d.lo+BigInt(i%5);ints.set(p.name,x);k++}
  if(o.gap){const y=BigInt(1+i%7);ints.set(o.gap[1],y);ints.set(o.gap[0],y+v)}
  if(o.equal)for(const n of ints.keys())ints.set(n,v);if(o.fix)ints.set(...o.fix);
  if(o.prime&&!prime(ints.get(o.prime))||o.residue&&ints.get(o.residue.name)%o.residue.M!==o.residue.r)continue;
  if(o.apex){if(s>1024)return out;const g=v,top=multiple(g)*(1n+BigInt(i)),at=(top<g*g?top*g*g:top)+o.apex.c;ints.set(o.apex.name,at);if(o.apex.less===o.apex.name)ints.set(o.apex.size,at+g);else if(o.apex.less)ints.set(o.apex.less,at-g);else ints.set(o.apex.size,g)}
  if((o.said||[]).some(({e,yes})=>truth(e,n=>ints.get(n)??null)!==yes)||(f.requires||[]).some(({e})=>truth(e,n=>ints.get(n)??null)===false))continue;
  const all_=lists_(f,decl);
  hit++;out.push(f.params.map(p=>{const d=decl(p);if(d.t==='int')return ints.get(p.name);const at_=all_.indexOf(p.name),own=like_(o.like,at_,all_.length),n=d.exact?Number(d.exact):Math.min(Number(d.cap),own==='last'?s:o.like==='last'||o.like==='last0'?2*s+i%7:s+(at_?i*5%9:0));return Array.from({length:n},(_,j)=>{const [lo,hi]=d.t.startsWith('text')?[0n,255n]:d.cells||[null,null];let x=own==='large'?n*3+64:cell(own,j,n)??(j*37+i)%101;x=BigInt(x);return lo!=null&&x<lo?lo:hi!=null&&x>hi?hi:x})}));
 }
 return out;
}
// Is there an input like this at all, at growing sizes?
function real(f,decl,r){
 const o=r.family;if(!(o.said||o.apex||o.prime||o.residue||(f.requires||[]).length||r.made))return true;
 const {execute}=node?require('./vm.js'):ExactVM;let n=0;
 const body={...f,body:[{k:'return',line:f.line,e:{k:'num',v:0n,line:f.line}}],fields:undefined,rel:undefined,deep:false,floor:undefined,ceiling:undefined,domain:undefined,type:'int',declaration:'int'};
 for(const args of samples(f,decl,r,512)){const x=execute([body],args);if(x.ok||x.code!=='Invalid')n++;if(n>4)return true}
 return false;
}
// A limit at given sizes.
const value=(x,at)=>{let s=0;for(const t of x.values()){let v=qv(t.c);for(const [n,[a,b,e]] of t.m){const z=n.startsWith(LOG)?BigInt(digits(at(n.slice(LOG.length)))):at(n);v*=Math.pow(Number(z),a)*Math.pow(digits(z),b)*Math.pow(2,e*Number(z))}s+=v}return s};
// Are these arguments in the family?
function member(f,decl,r,args){
 const o=r.family,at=n=>{const l=/^len\((.*)\)$/.exec(n),x=args[f.params.findIndex(p=>p.name===(l?l[1]:n))]??null;return l&&x?BigInt(x.length):x},W=family(f,decl,o).W;
 const lists=lists_(f,decl);if(o.like==='last'||o.like==='last0'){const L=n=>args[f.params.findIndex(p=>p.name===n)].length;if(o.like==='last'?L(lists[0])<2*L(lists.at(-1)):L(lists[1])<2*L(lists[0]))return false}
 if(r.made)return samples(f,decl,r).some(v=>v.every((x,i)=>x===args[i]));
 for(const [i,p] of f.params.entries()){
  const x=args[i];if(decl(p).t!=='int'){const own=like_(o.like,lists.indexOf(p.name),lists.length);if(!decl(p).exact&&BigInt(x.length)<W.low.get('len('+p.name+')'))return false;if(o.like==='large'?!x.length||!x.every(v=>v===x[0])||x[0]<64n||x[0]<BigInt(x.length):o.like&&![...x].every((v,j)=>BigInt(v)===BigInt(cell(own,j,x.length))))return false;continue}
  if(o.equal&&x!==at(o.equal))return false;if(o.fix&&p.name===o.fix[0]){if(x!==o.fix[1])return false;continue}
  if(o.gap&&p.name===o.gap[0]){if(x-at(o.gap[1])<(o.low||64n))return false;continue}
  if(W.low.has(p.name)&&(o.first<0&&p===f.params.find(p=>decl(p).t==='int')?-x:x)<W.low.get(p.name))return false;
 }
 if(o.apex){const g=at(o.apex.size)-(o.apex.less?at(o.apex.less):0n),q=at(o.apex.name)-o.apex.c;if(g>4096n||q<g*g||q%multiple(g))return false}
 return !(o.prime&&!prime(at(o.prime)))&&!(o.residue&&at(o.residue.name)%o.residue.M!==o.residue.r)&&(o.said||[]).every(({e,yes})=>truth(e,at)===yes);
}
return {hunt,attempt,search,count,samples,member,value,truth,formula,show,World,poly,atom,con,add,sub,mul,scale,series,total,recursion,constant,heavy,terms,Q};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Least;
