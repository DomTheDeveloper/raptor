/* Relations between integer variables. The checker asks this pass only after
   its interval rules fail. A fact is an integer polynomial known to be >= 0.
   Products of variables are treated as extra unknowns, so every deduction is
   linear and exact. Failure to prove a claim never accepts anything. */
const Relations=(()=>{
'use strict';
const Known=typeof module!=='undefined'&&module.exports?require('./theory.js'):Theory,Lower=()=>typeof module!=='undefined'&&module.exports?require('./least.js'):typeof Least==='undefined'?null:Least;
const limits={work:250000,rows:160,paths:16,candidates:600,terms:24,degree:4};
class GiveUp extends Error{}
// Polynomials: constant c plus a map from sorted atom products to coefficients.
const constant=c=>({c,t:new Map()});
const isConst=p=>p.t.size===0;
const atom=id=>({c:0n,t:new Map([[id,1n]])});
function combine(p,q,k){
 const t=new Map(p.t);
 for(const [m,a] of q.t){const v=(t.get(m)??0n)+a*k;if(v)t.set(m,v);else t.delete(m)}
 return {c:p.c+q.c*k,t};
}
const add=(p,q)=>combine(p,q,1n),sub=(p,q)=>combine(p,q,-1n);
const scale=(p,k)=>combine(constant(0n),p,k),shift=(p,k)=>({c:p.c+k,t:p.t});
const split=new Map();
const factors=m=>{let f=split.get(m);if(!f){if(split.size>5000)split.clear();split.set(m,f=m.split('*'))}return f};
const terms=p=>p.t.text??=[...p.t].map(([m,a])=>m+':'+a).sort().join(' ');   // the terms of a number never change
function times(p,q){
 let out=constant(p.c*q.c);
 const put=(m,a)=>{const v=(out.t.get(m)??0n)+a;if(v)out.t.set(m,v);else out.t.delete(m)};
 if(p.c)for(const [m,a] of q.t)put(m,a*p.c);
 if(q.c)for(const [m,a] of p.t)put(m,a*q.c);
 for(const [m,a] of p.t)for(const [n,b] of q.t){
  const f=[...factors(m),...factors(n)].sort();
  if(f.length>limits.degree)return null;
  put(f.join('*'),a*b);
 }
 return out.t.size>limits.terms?null:out;
}
const big=x=>x<0n?-x:x;
function gcd(a,b){a=big(a);b=big(b);while(b)[a,b]=[b,a%b];return a}
const floorDiv=(a,b)=>a>=0n||a%b===0n?a/b:a/b-1n;
/* Fourier-Motzkin elimination with integer tightening. infeasible returns true only when
   the constraints p >= 0 have no integer solution.

   Nearly all the time of the prover goes here, so an unknown is a number, and a row
   keeps its terms in two arrays. The sum of coefficient times key is the same for
   the same terms in any order, so it finds equal rows without giving them a name.
   There are two versions, step for step the same. quick has coefficients in machine
   numbers. If one of them is not exact any more, large does the whole question again.
   tests/kernel.js compares both with a plain version. */
class Large extends Error{}
let left=null,witness=null;   // the steps of the last elimination that found no contradiction, see model
const LARGE=new Large(),ids=new Map(),keys=[],places=[],stamps=[],columns=[];let stamp=0,epoch=0;
function number(m){
 let i=ids.get(m);
 if(i===undefined){i=ids.size;ids.set(m,i);let k=i+0x9e3779b9|0;k=Math.imul(k^k>>>16,0x85ebca6b);k=Math.imul(k^k>>>13,0xc2b2ae35);keys.push((k^k>>>16)|1);places.push(0);stamps.push(0);columns.push(null)}
 return i;
}
const exact=v=>{if(v>9007199254740991||v< -9007199254740991)throw LARGE;return v};
const common=(a,b)=>{a=a<0?-a:a;b=b<0?-b:b;while(b){const r=a%b;a=b;b=r}return a};
// The terms of a fact, divided by what they have in common. They never change, so this is done once.
function pack(t){
 let p=t.pack;if(p&&p.epoch===epoch)return p.n?p:null;
 const n=[],a=[];let g=0,h=0;
 for(const [m,v] of t){const x=Number(v);if(x>9007199254740991||x< -9007199254740991){t.pack={epoch,n:null};return null}n.push(number(m));a.push(x);if(g!==1)g=common(g,x)}
 if(g>1)for(let i=0;i<a.length;i++)a[i]/=g;
 for(let i=0;i<a.length;i++)h=h+Math.imul(a[i],keys[n[i]])|0;
 return t.pack={epoch,n,a,h,g:BigInt(g),one:g<=1};
}
// Rows in the order in which they came. Of two with the same terms, the stronger stays, in the place of the first.
// One table is live at a time. Once a pivot is chosen its source only
// needs the ordered list. Recycle the hash buckets for the destination.
// Numeric hashes are only a filter. Always compare the full coefficient
// maps, including equality under a different insertion order.
class Rows{
 constructor(table){
  this.list=[];this.table=table;
  if(++table.tag===0x7fffffff){table.tags.fill(0);table.tag=1}
 }
 match(n,a,h,sign){
  const t=this.table,b=h&255;
  if(t.tags[b]!==t.tag)return -1;
  for(let j=t.heads[b];j>=0;j=t.links[j]){
   const r=this.list[j];
   if(r.h!==h||r.n.length!==n.length)continue;
   let same=true;
   for(let i=0;i<n.length&&same;i++){const x=n[i],v=sign*a[i];if(r.n[i]===x)same=r.a[i]===v;else{const at=r.n.indexOf(x);same=at>=0&&r.a[at]===v}}
   if(same)return j;
  }
  return -1;
 }
 find(n,a,h,sign){const j=this.match(n,a,h,sign);return j<0?null:this.list[j]}
 put(n,a,h,c,row){
  const j=this.match(n,a,h,1);
  if(j>=0){
   // A previous round may retain this row as a witness. Replace the
   // reference, never the row, when a stricter constraint supersedes it.
   if(c<this.list[j].c)this.list[j]=row||{n,a,h,c};
   return;
  }
  const t=this.table,b=h&255,i=this.list.length;
  t.links[i]=t.tags[b]===t.tag?t.heads[b]:-1;
  t.tags[b]=t.tag;t.heads[b]=i;
  this.list.push(row||{n,a,h,c});
 }
}
// x*p + y*q, in the order of p. What cancels is left out. Returns the number of terms.
let N=null,A=null;
function mix(p,x,q,y){
 const n=p.n,a=p.a,m=q.n,b=q.a,out=[],val=[];stamp++;let gone=0;
 for(let i=0;i<n.length;i++){const k=n[i];stamps[k]=stamp;places[k]=i;out.push(k);val.push(x===1?a[i]:exact(a[i]*x))}
 for(let i=0;i<m.length;i++){
  const k=m[i],v=y===1?b[i]:exact(b[i]*y);
  if(stamps[k]===stamp){const j=places[k];if((val[j]=exact(val[j]+v))===0)gone++}
  else{out.push(k);val.push(v)}
 }
 if(gone){let j=0;for(let i=0;i<out.length;i++)if(val[i]!==0){out[j]=out[i];val[j++]=val[i]}out.length=val.length=j}
 N=out;A=val;return out.length;
}
// keep: an unknown that stays. Then left holds its limits at the end.
function quick(facts,spend,keep){
 // A nested solver call from spend has its own scratch table. Stale
 // indices are invisible after advancing the generation counter.
 const table=available||{heads:new Int32Array(256),tags:new Int32Array(256),links:[],tag:0};
 available=null;
 try{return eliminate(facts,spend,keep,table)}
 finally{if(table.tag<0x7fffffff&&table.links.length<4096)available=table}
}
let available=null;
function eliminate(facts,spend,keep,table){
 let rows=new Rows(table);const steps=[];witness=null;
 // Divide by the common factor and keep the row. True if it says that a negative number is not negative.
 function put(rows,c){
  const n=N,a=A,len=n.length;if(!len)return c<0n;
  let g=0,h=0;for(let i=0;i<len;i++){g=common(g,a[i]);if(g===1)break}
  if(g>1){for(let i=0;i<len;i++)a[i]/=g;c=floorDiv(c,BigInt(g))}
  for(let i=0;i<len;i++)h=h+Math.imul(a[i],keys[n[i]])|0;
  rows.put(n,a,h,c);return false;
 }
 for(const p of facts){
  if(!p.t.size){if(p.c<0n)return true;continue}
  const k=pack(p.t);if(!k)throw LARGE;rows.put(k.n,k.a,k.h,k.one?p.c:floorDiv(p.c,k.g));
 }
 for(let again=true;again;){
  again=false;
  for(const row of rows.list){
   const other=rows.find(row.n,row.a,-row.h|0,-1);
   if(!other||row.c+other.c!==0n)continue;
   let at=0;const {n,a}=row;while(at<a.length&&(a[at]!==1&&a[at]!==-1||n[at]===keep))at++;if(at===a.length)continue;
   const x=n[at],sign=a[at],next=new Rows(table);steps.push({x,row});
   for(const r of rows.list){
    const i=r.n.indexOf(x);
    if(i<0){next.put(r.n,r.a,r.h,r.c,r);continue}
    const k=-r.a[i]*sign;mix(r,1,row,k);
    if(put(next,r.c+row.c*BigInt(k)))return true;
   }
   spend(rows.list.length);rows=next;again=true;break;
  }
 }
 for(;;){
  // Which unknown is cheapest to remove? The first one met wins a tie.
  const met=[];stamp++;
  for(const {n,a} of rows.list)for(let i=0;i<n.length;i++){
   const m=n[i];let e;if(stamps[m]!==stamp){stamps[m]=stamp;columns[m]=e={m,up:0,down:0};met.push(e)}else e=columns[m];
   if(a[i]>0)e.up++;else e.down++;
  }
  let best=-1,cost=Infinity;
  for(const {m,up,down} of met)if(m!==keep&&up*down-up-down<cost){cost=up*down-up-down;best=m}
  if(best<0){
   if(keep===undefined)witness=steps;
   else{left={lo:null,hi:null};for(const {a,c} of rows.list){const k=floorDiv(c,BigInt(a[0]>0?a[0]:-a[0]));if(a[0]>0)left.lo=-k;else left.hi=k}}
   return false;
  }
  const next=new Rows(table),plus=[],minus=[],up=[],down=[];steps.push({x:best,plus,minus});
  for(const r of rows.list){const i=r.n.indexOf(best);if(i<0)next.put(r.n,r.a,r.h,r.c,r);else if(r.a[i]>0){plus.push(r);up.push(r.a[i])}else{minus.push(r);down.push(-r.a[i])}}
  spend(plus.length*minus.length+1);
  for(let i=0;i<plus.length;i++)for(let j=0;j<minus.length;j++){
   const p=plus[i],q=minus[j],a=up[i],b=down[j],g=a===1||b===1?1:common(a,b),x=b/g,y=a/g;
   mix(p,x,q,y);
   if(put(next,(x===1?p.c:p.c*BigInt(x))+(y===1?q.c:q.c*BigInt(y))))return true;
   if(next.list.length>limits.rows)return false;
  }
  rows=next;
 }
}
const low=v=>Number(BigInt.asIntN(32,v));
function packLarge(t){
 const n=[],a=[];let g=0n,h=0;
 for(const [m,v] of t){n.push(number(m));a.push(v);if(g!==1n)g=gcd(g,v)}
 if(g>1n)for(let i=0;i<a.length;i++)a[i]/=g;
 for(let i=0;i<a.length;i++)h=h+Math.imul(low(a[i]),keys[n[i]])|0;
 return {n,a,h,g};
}
// The same three with coefficients of any size.
class LargeRows{
 constructor(){this.list=[];this.at=new Map()}
 find(n,a,h,sign){
  for(let r=this.at.get(h);r;r=r.next){
   if(r.n.length!==n.length)continue;
   let same=true;
   for(let i=0;i<n.length&&same;i++){const x=n[i],v=sign*a[i];if(r.n[i]===x)same=r.a[i]===v;else{const j=r.n.indexOf(x);same=j>=0&&r.a[j]===v}}
   if(same)return r;
  }
  return null;
 }
 put(n,a,h,c){
  const old=this.find(n,a,h,1n);
  if(old){if(c<old.c){old.c=c;old.n=n;old.a=a}return}
  const r={n,a,h,c,next:this.at.get(h)};this.at.set(h,r);this.list.push(r);
 }
}
function mixLarge(p,x,q,y){
 const n=p.n,a=p.a,m=q.n,b=q.a,out=[],val=[];stamp++;let gone=0;
 for(let i=0;i<n.length;i++){const k=n[i];stamps[k]=stamp;places[k]=i;out.push(k);val.push(x===1n?a[i]:a[i]*x)}
 for(let i=0;i<m.length;i++){
  const k=m[i],v=y===1n?b[i]:b[i]*y;
  if(stamps[k]===stamp){const j=places[k];if((val[j]+=v)===0n)gone++}
  else{out.push(k);val.push(v)}
 }
 if(gone){let j=0;for(let i=0;i<out.length;i++)if(val[i]!==0n){out[j]=out[i];val[j++]=val[i]}out.length=val.length=j}
 N=out;A=val;return out.length;
}
function large(facts,spend){
 let rows=new LargeRows();
 // Divide by the common factor and keep the row. True if it says that a negative number is not negative.
 function put(rows,c){
  const n=N,a=A,len=n.length;if(!len)return c<0n;
  let g=0n,h=0;for(let i=0;i<len;i++){g=gcd(g,a[i]);if(g===1n)break}
  if(g>1n){for(let i=0;i<len;i++)a[i]/=g;c=floorDiv(c,g)}
  for(let i=0;i<len;i++)h=h+Math.imul(low(a[i]),keys[n[i]])|0;
  rows.put(n,a,h,c);return false;
 }
 for(const p of facts){
  if(!p.t.size){if(p.c<0n)return true;continue}
  const k=packLarge(p.t);rows.put(k.n,k.a,k.h,k.g===1n?p.c:floorDiv(p.c,k.g));
 }
 for(let again=true;again;){
  again=false;
  for(const row of rows.list){
   const other=rows.find(row.n,row.a,-row.h|0,-1n);
   if(!other||row.c+other.c!==0n)continue;
   let at=0;const {n,a}=row;while(at<a.length&&a[at]!==1n&&a[at]!==-1n)at++;if(at===a.length)continue;
   const x=n[at],sign=a[at],next=new LargeRows();
   for(const r of rows.list){
    const i=r.n.indexOf(x);
    if(i<0){next.put(r.n,r.a,r.h,r.c);continue}
    const k=-r.a[i]*sign;mixLarge(r,1n,row,k);
    if(put(next,r.c+row.c*k))return true;
   }
   spend(rows.list.length);rows=next;again=true;break;
  }
 }
 for(;;){
  // Which unknown is cheapest to remove? The first one met wins a tie.
  const met=[];stamp++;
  for(const {n,a} of rows.list)for(let i=0;i<n.length;i++){
   const m=n[i];let e;if(stamps[m]!==stamp){stamps[m]=stamp;columns[m]=e={m,up:0,down:0};met.push(e)}else e=columns[m];
   if(a[i]>0n)e.up++;else e.down++;
  }
  let best=-1,cost=Infinity;
  for(const {m,up,down} of met)if(up*down-up-down<cost){cost=up*down-up-down;best=m}
  if(best<0)return false;
  const next=new LargeRows(),plus=[],minus=[],up=[],down=[];
  for(const r of rows.list){const i=r.n.indexOf(best);if(i<0)next.put(r.n,r.a,r.h,r.c);else if(r.a[i]>0n){plus.push(r);up.push(r.a[i])}else{minus.push(r);down.push(-r.a[i])}}
  spend(plus.length*minus.length+1);
  for(let i=0;i<plus.length;i++)for(let j=0;j<minus.length;j++){
   const p=plus[i],q=minus[j],a=up[i],b=down[j],g=a===1n||b===1n?1n:gcd(a,b),x=b/g,y=a/g;
   mixLarge(p,x,q,y);
   if(put(next,p.c*x+q.c*y))return true;
   if(next.list.length>limits.rows)return false;
  }
  rows=next;
 }
}
/* An example: integers for all unknowns that make every fact true, or null. The steps of the
   elimination give it backwards. A claim that is false in the example does not follow from the
   facts, so nobody has to try to prove it. The caller tests the example itself. */
function example(steps,turn){
 const at=new Map(),rest=(r,x)=>{let s=r.c,k=0;for(let i=0;i<r.n.length;i++){const m=r.n[i];if(m===x)k=r.a[i];else{const v=at.get(m);if(v===undefined)at.set(m,0n);else if(v)s+=BigInt(r.a[i])*v}}return [s,BigInt(k)]};
 for(let i=steps.length-1;i>=0;i--){
  const {x,row,plus,minus}=steps[i];
  if(row){const [s,k]=rest(row,x);at.set(x,-s*k);continue}
  let lo=null,hi=null;
  for(const r of plus){const [s,k]=rest(r,x),v=-floorDiv(s,k);if(lo===null||v>lo)lo=v}
  for(const r of minus){const [s,k]=rest(r,x),v=floorDiv(s,-k);if(hi===null||v<hi)hi=v}
  if(lo!==null&&hi!==null&&lo>hi)return null;
  // At one end, near it, far from it or in the middle, so that several examples differ.
  const way=turn%4,far=way===0?0n:way===1?BigInt(100+i*37%911):way===2?BigInt(i%3):BigInt(5+i*7%23);
  at.set(x,lo===null?hi===null?far:hi-far:hi===null||hi-lo>=far?lo+far:way===1?hi:(lo+hi)/2n);
 }
 return at;
}
/* The same system comes back many times: every range that is tried means a new analysis, and most
   of what it asks was asked before. So the answers are kept, with the effort that they took, which
   is spent again. Nothing depends on whether an answer was kept. recent and older hold the last
   questions by a number made from all their facts, and every fact is compared. */
let recent=new Map(),older=new Map(),held=0;
const alike=(x,y)=>{
 if(x===y)return true;
 if(x.c!==y.c)return false;
 if(x.t===y.t)return true;
 if(x.t.size!==y.t.size)return false;
 if(!x.t.size)return true;
 const p=x.t.pack,q=y.t.pack;if(p===q)return true;
 if(p.h!==q.h||p.g!==q.g||p.n.length!==q.n.length)return false;
 for(let i=0;i<p.n.length;i++)if(p.n[i]!==q.n[i]||p.a[i]!==q.a[i])return false;
 return true;
};
const same_=(xs,ys)=>{if(xs.length!==ys.length)return false;for(let i=0;i<xs.length;i++)if(!alike(xs[i],ys[i]))return false;return true};
function infeasible(facts,spend){
 if(ids.size>200000){epoch++;ids.clear();keys.length=places.length=stamps.length=columns.length=stamp=0;recent=new Map();older=new Map();held=0}
 let h=facts.length,small=true;
 for(const p of facts){const k=p.t.size?pack(p.t):null;if(p.t.size&&!k){small=false;break}h=Math.imul(h,0x01000193)^(k?k.h:0);h=Math.imul(h,0x01000193)^Number(p.c)|0}
 let old=null;
 if(small){for(let r=recent.get(h);r&&!old;r=r.next)if(same_(r.facts,facts))old=r;for(let r=older.get(h);r&&!old;r=r.next)if(same_(r.facts,facts))old=r}
 if(old&&(!spend.room||spend.room()>=old.spent)){spend(old.spent);witness=old.witness;return old.bad}
 let spent=0;
 try{
  const bad=quick(facts,n=>{spent+=n;spend(n)});
  if(small&&!old){
   // A witness retains elimination rows and their sparse coefficients.
   // Keep two small generations rather than pinning every solved system.
   // Misses rerun the identical proof and charge the same work.
   if((held+=facts.length+(witness?.length||0)*4)>24000){older=recent;recent=new Map();held=0}
   recent.set(h,{facts:facts.slice(),bad,witness,spent,next:recent.get(h)});
  }
  return bad;
 }
 catch(e){
  if(e!==LARGE)throw e;
  // The same steps again. What was paid for is not paid twice.
  witness=null;return large(facts,n=>{const paid=Math.min(n,spent);spent-=paid;if(n>paid)spend(n-paid)});
 }
}
// Keep the constraints that share an unknown, directly or not, with the goal.
const linked=new WeakMap();
function parts(f){
 // A product is linked to facts about each of its factors.
 let all=linked.get(f.t);if(all)return all;
 all=[];for(const m of f.t.keys()){all.push(m);if(m.includes('*'))all.push(...factors(m))}
 linked.set(f.t,all);return all;
}
function related(facts,goal){
 const seen=new Set(parts(goal)),out=[],rest=new Set(facts);
 for(let grew=true;grew;){
  grew=false;
  for(const f of rest){
   const all=parts(f);
   if(all.some(m=>seen.has(m))){rest.delete(f);out.push(f);for(const m of all)if(!seen.has(m)){seen.add(m);grew=true}}
  }
 }
 return out;
}
const comparisons=new Set(['<','<=','>','>=','==','!=']);
const inverse={'<':'>=','<=':'>','>':'<=','>=':'<','==':'!=','!=':'=='};
function writes(body,out=new Set()){
 for(const s of body){
  if(s.k==='set')out.add(s.name);
  if(s.body)writes(s.body,out);
  if(s.yes){writes(s.yes,out);writes(s.no,out)}
  for(const a of s.arms||[])writes(a.body,out);
 }
 return out;
}
// Does this block always end the function, or drop the flag that keeps a loop going?
const leaves=body=>{const s=body.at(-1);return !!s&&(s.k==='return'||s.k==='set'&&s.e.k==='num'&&s.e.v===0n||s.k==='if'&&leaves(s.yes)&&leaves(s.no))};
function literals(body,out=new Set()){
 const walk=e=>{if(!e)return;if(e.k==='num')out.add(e.v);walk(e.a);walk(e.b);walk(e.index);(e.args||[]).forEach(walk)};
 for(const s of body){
  walk(s.e);walk(s.index);
  if(s.k==='for'&&!s.from){out.add(s.start);out.add(s.start+BigInt(s.count))}
  if(s.body)literals(s.body,out);
  if(s.yes){literals(s.yes,out);literals(s.no,out)}
  for(const a of s.arms||[])literals(a.body,out);
 }
 return out;
}
const unary=e=>e.k==='num'||e.k==='name'||e.k==='binary'&&!comparisons.has(e.op)&&unary(e.a)&&unary(e.b)||
 e.k==='call'&&['len','min','max'].includes(e.name)&&e.args.every(unary);
// The arrays that a block may change.
const altering=new WeakMap();
function alters(body){
 let out=altering.get(body);if(out)return out;
 out=new Set();const walk=x=>{if(!x||typeof x!=='object')return;if(x.k==='put'||x.k==='array')out.add(x.name);if(x.k==='call')for(const i of x.changes||[])if(x.args[i]?.name)out.add(x.args[i].name);for(const v of Object.values(x))if(v&&typeof v==='object')walk(v)};
 walk(body);altering.set(body,out);return out;
}
const writes_=x=>{const out=new Set();(function look(x){if(!x||typeof x!=='object')return;if(x.name&&['set','let','var','for','array'].includes(x.k))out.add(x.name);if(x.k==='unpack')x.names.forEach(n=>out.add(n));if(x.tag==='Ok')out.add(x.name);for(const v of Object.values(x))if(v&&typeof v==='object')look(v)})(x);return out};
// The tests of an element against a number: [array, operator, number].
const turn_={'<':'>','<=':'>=','>':'<','>=':'<=','==':'==','!=':'!='};
const tests_=e=>e.k==='logic'?[...tests_(e.a),...tests_(e.b)]:e.k==='binary'&&turn_[e.op]?e.a.k==='index'&&e.b.k==='num'?[[e.a.name,e.op,e.b.v]]:e.b.k==='index'&&e.a.k==='num'?[[e.b.name,turn_[e.op],e.a.v]]:[]:[];
/* A function that calls itself and marks what it has seen in an array of its caller, as in
     if seen[u]: return; seen[u] = true; ...; visit(v, seen)
   Then the elements that are not marked yet are fewer at every call, so the calls run out. */
function visited(fn,body){
 const out=[],arrays=new Map(fn.params.filter(p=>p.changed&&p.exact&&/^int/.test(p.type)).map(p=>[p.name,p])),passed=new Set();if(!arrays.size)return out;
 (function look(x){if(!x||typeof x!=='object')return;if(x.k==='call'&&x.name===fn.name)fn.params.forEach((p,i)=>{if(arrays.has(p.name)&&x.args[i]?.k==='name')passed.add(p.name)});for(const v of Object.values(x))if(v&&typeof v==='object')look(v)})(body);
 const puts=new Map(),found=[];
 (function look(x){if(!x||typeof x!=='object')return;if(x.k==='put'&&passed.has(x.name))puts.set(x.name,[...puts.get(x.name)||[],x.e]);if((x.k==='if'||x.k==='while')&&x.e)for(const t of tests_(x.e))if(passed.has(t[0]))found.push(t);for(const v of Object.values(x))if(v&&typeof v==='object')look(v)})(body);
 const is=(v,op,c)=>op==='<'?v<c:op==='<='?v<=c:op==='>'?v>c:op==='>='?v>=c:op==='=='?v===c:v!==c;
 for(const [name,op,c] of found)for(const how of [op,inverse[op]]){
  // A mark that is a number says which of the two sides is the marked one.
  if(!puts.has(name)||puts.get(name).every(e=>e.k==='num'&&is(e.v,how,c)))continue;
  if(out.length<4&&!out.some(t=>t.name===name&&t.op===how&&t.c===c))out.push({name,op:how,c,mates:[],size:BigInt(arrays.get(name).exact),given:true});
 }
 // Every value but one has a test of its own. Then that one is new: 0 in a search with 0 new, 1 open, 2 done.
 for(const [name,p] of arrays)if(puts.has(name)&&p.cells?.domain){
  const [lo,hi]=p.cells.domain,met=new Set(found.filter(t=>t[0]===name&&(t[1]==='=='||t[1]==='!=')).map(t=>t[2]));if(met.size<2||hi-lo!==BigInt(met.size))continue;
  for(let c=lo;c<=hi;c++)if(!met.has(c)&&out.length<5&&!puts.get(name).every(e=>e.k==='num'&&e.v===c)&&!out.some(t=>t.name===name&&t.op==='=='&&t.c===c))out.unshift({name,op:'==',c,mates:[],size:BigInt(p.exact),given:true});
 }
 return out;
}
/* What a function that calls itself may ask of its callers, so that its lists have room:
     order has a free place for each element of seen that is not marked yet        {at,op,c}
     and besides, seen[here] is one of those                                       {at,op,c,here}
     path has as many free places as there are elements from i on                  {of,by}
     or n free places, for a parameter or a small number                           {by} {n}
     or m * n + e, for a call that appends m times and a last one that appends e   {by,times,plus}
     or hi - lo and perhaps one more, for the places between two parameters        {by,less,plus}
     or (a * k^n + c) / q, if one call makes k calls with a smaller n              {by,grow:k,times:a,plus:c,over:q}
     or m * digits(n) + e, if it calls itself with n / k                           {by,parts:k,times,plus}
   In the last ones, n can also be what is left up to a limit: 6 - row               {by,...,upto}
   A counter that such a function shares, as in found[0] += 1, is like the length of a list: its
   room is what is left up to the limit of its type. found[0] -= 1 is the same thing upside down.
   The ones that ask for less come first, since the first that works is taken.   and nothing at all {}: then only what a call does to the length is of interest. engine.js
   tries one after the other when the room of a list has no other proof. */
function rooms(fn,body,output){
 const at=x=>fn.params.findIndex(p=>p.name===x),own=p=>p.name[0]!=='$',ints=fn.params.filter(p=>p.type==='int'&&own(p)).slice(0,3).map(p=>at(p.name));
 // A function that it calls may ask for the same.
 const asked=[];(function look(x){if(!x||typeof x!=='object')return;if(x.k==='call'&&x.changes&&x.name!==fn.name)for(const {kind} of output(x.name)?.pacts||[])if(kind.at!==undefined){const a=at(x.args[kind.at].name);if(a>=0&&fn.params[a].changed&&fn.params[a].exact)asked.push({at:a,op:kind.op,c:kind.c})}for(const v of Object.values(x))if(v&&typeof v==='object')look(v)})(body);
 const marks=[...asked,...visited(fn,body).map(t=>({at:at(t.name),op:t.op,c:t.c}))].filter((m,i,a)=>a.findIndex(x=>x.at===m.at&&x.op===m.op&&x.c===m.c)===i),there=(x,name,out=new Set())=>{if(x&&typeof x==='object'){if(x.k==='index'&&x.name===name&&x.index.k==='name'&&ints.includes(at(x.index.name)))out.add(at(x.index.name));for(const v of Object.values(x))if(v&&typeof v==='object')there(v,name,out)}return out};
 const more=[];for(const list of lists_(fn,body))for(const k of shapes(fn,body,list,ints))if(!more.some(x=>same_kind(x,k)))more.push(k);
 return [{},...marks,...marks.flatMap(m=>[...there(body,fn.params[m.at].name)].map(here=>({...m,here}))),...fn.params.filter(p=>p.type!=='int'&&own(p)&&!p.exact&&!p.list).slice(0,2).flatMap(p=>ints.slice(0,2).map(by=>({of:at(p.name),by}))),...more.filter(k=>k.parts||k.less!==undefined).slice(0,6),...ints.map(by=>({by})),...[1n,2n,3n,4n].map(n=>({n})),...more.filter(k=>k.grow||k.times!==undefined&&!k.parts).slice(0,4)];
}
const same_kind=(a,b)=>['by','less','times','plus','grow','over','parts'].every(k=>a[k]===b[k])&&a.upto?.c===b.upto?.c&&a.upto?.by===b.upto?.by;
/* How often does one run call the function again, and how often does it append? Every way through
   the body is followed. This is only a guess at what to ask for. Whether it is enough is proved. */
function shapes(fn,body,list,ints){
 const at=name=>fn.params.findIndex(p=>p.name===name),calls=[],ends=[];let odd=false,trip=0;
 const inside=x=>{let n=0;(function look(x){if(!x||typeof x!=='object')return;if(x.k==='call'&&x.name===fn.name){n++;if(!calls.includes(x))calls.push(x)}for(const v of Object.values(x))if(v&&typeof v==='object')look(v)})(x);return n};
 const most=(xs,k)=>xs.reduce((m,x)=>x[k]>m?x[k]:m,0);
 const go=(stmts,ways)=>{for(const s of stmts){
  if(odd||!ways.length)return ways;
  if(s.k==='if'){const n=inside(s.e),from=ways.map(([c,a])=>[c+n,a]);ways=[...go(s.yes,from),...go(s.no,from)].filter((w,i,all)=>all.findIndex(x=>x[0]===w[0]&&x[1]===w[1])===i);if(ways.length>32)odd=true;continue}
  if(s.k==='for'||s.k==='while'||s.k==='forever'||s.arms){
   const kept=ends.length,one=s.body?go(s.body,[[0,0]]):[],c=most(one,0),a=most(one,1),n=s.k==='for'&&!s.from?s.count:null;ends.length=kept;
   // Without calls: what a trip appends, times a number that is given.
   if(!s.arms&&!c&&a&&!inside(body)&&(n===null||n===undefined)&&s.k!=='forever'){trip+=a;continue}
   if(s.arms||(c||a)&&(n===null||n===undefined||n>16)){odd=true;return ways}
   ways=ways.map(([x,y])=>[x+c*(n||0),y+a*(n||0)]);continue;
  }
  const c=inside(s.k==='assert'?null:s),up=list.how==='cell'?steps_of(fn,s,list):s.k==='set'&&s.name==='$len_'+list.list&&s.e.k==='binary'&&s.e.op==='+'&&s.e.b.k==='num'?Number(s.e.b.v):0;
  ways=ways.map(([x,y])=>[x+c,y+up]);if(s.k==='return'){ends.push(...ways);return []}
 }return ways};
 const rest=go(body,[[0,0]]);if(odd)return [];
 const all=[...ends,...rest],again=all.filter(w=>w[0]),k=BigInt(most(all,0)),m=BigInt(most(again,1)),e=BigInt(most(all.filter(w=>!w[0]),1)),out=[];
 if(!calls.length&&trip&&(trip>1||e))for(const by of ints)out.push({by,times:BigInt(trip),plus:e});
 if(!calls.length||k<1n||k>16n||!m&&!e)return out;
 for(const by of ints){
  const name=fn.params[by].name,args=calls.map(c=>c.args[by]),less=args.every(a=>a?.k==='binary'&&a.op==='-'&&a.a.k==='name'&&a.a.name===name&&a.b.k==='num'&&a.b.v>0n),part=args.every(a=>a?.k==='binary'&&a.op==='/'&&a.a.k==='name'&&a.a.name===name&&a.b.k==='num'&&a.b.v>1n);
  if(less&&k===1n)out.push({by,times:m,plus:e});
  // row + 1 in each call, and row == 6 ends it: then n is 6 - row.
  if(args.every(a=>a?.k==='binary'&&a.op==='+'&&a.a.k==='name'&&a.a.name===name&&a.b.k==='num'&&a.b.v>0n))for(const upto of limits_of(fn,body,name,calls)){
   if(k===1n)out.push({by,upto,times:m,plus:e});else{const a=(k-1n)*e+m,g=gcd(gcd(a,m),k-1n);out.push({by,upto,grow:k,times:a/g,plus:-m/g,over:(k-1n)/g})}
  }
  // T(n) = k T(n - 1) + m and T(0) = e give (k - 1) T(n) = ((k - 1) e + m) k^n - m.
  if(less&&k>1n){const a=(k-1n)*e+m,g=gcd(gcd(a,m),k-1n);out.push({by,grow:k,times:a/g,plus:-m/g,over:(k-1n)/g})}
  if(part&&k===1n)out.push({by,parts:args.reduce((b,a)=>b===null||a.b.v<b?a.b.v:b,null),times:m,plus:e});
 }
 // lo < hi, lo <= hi and the like.
 (function look(x){if(!x||typeof x!=='object')return;if(x.k==='binary'&&comparisons.has(x.op)&&x.a.k==='name'&&x.b.k==='name'){const a=at(x.a.name),b=at(x.b.name);if(ints.includes(a)&&ints.includes(b)&&a!==b)for(const [by,less] of [[Math.max(a,b),Math.min(a,b)],[Math.min(a,b),Math.max(a,b)]])for(const plus of [0n,1n])if(!out.some(o=>o.by===by&&o.less===less&&o.plus===plus))out.push({by,less,plus})}for(const v of Object.values(x))if(v&&typeof v==='object')look(v)})(body);
 return out;
}
// Where does a variable that goes up end? For each test against a number, or against an input that every call hands on.
function limits_of(fn,body,name,calls){
 const out=[],at=x=>fn.params.findIndex(p=>p.name===x&&p.type==='int');
 (function look(x){if(!x||typeof x!=='object')return;
  if(x.k==='binary'&&turn_[x.op]&&x.op!=='!=')for(const [a,op,b] of [[x.a,x.op,x.b],[x.b,turn_[x.op],x.a]])if(a.k==='name'&&a.name===name){
   const c=op==='>'||op==='<='?1n:0n,i=b.k==='name'?at(b.name):-1,l=b.k==='num'?{c:b.v+c}:i>=0&&calls.every(e=>e.args[i]?.k==='name'&&e.args[i].name===b.name)?{by:i,c}:null;
   if(l&&out.length<2&&!out.some(o=>o.c===l.c&&o.by===l.by))out.push(l);
  }
  for(const v of Object.values(x))if(v&&typeof v==='object')look(v)})(body);
 return out;
}
// By how much does this statement raise the counter, at most? found[0] += 2 or total[0] += weight[v]
function steps_of(fn,s,{of,place,sign}){
 if(s.k!=='let'||s.into?.name!==of||s.into.place!==place||s.e.k!=='binary')return 0;
 const own=e=>e.k==='index'&&e.name===of&&e.index.k==='num'&&e.index.v===place,ends=e=>e.k==='num'?[e.v,e.v]:e.k==='name'?fn.params.find(p=>p.name===e.name)?.domain:e.k==='index'?fn.params.find(p=>p.name===e.name)?.cells?.domain:null;
 const {op,a,b}=s.e,d=own(a)&&(op==='+'||op==='-')?ends(b):own(b)&&op==='+'?ends(a):null;if(!d)return 0;
 const k=(op==='+')===(sign>0n)?d[1]:d[0]===null?null:-d[0];return k!==null&&k>0n&&k<1n<<40n?Number(k):0;
}
// The parameters that hold the lengths of lists: the first is a number, the others are arrays of one.
// And the counters: elements of an array of the caller that have a limit and go up or down here by a known number.
const listed=new WeakMap();
function lists_(fn,body){
 let out=listed.get(body);if(out)return out;
 out=fn.params.flatMap((p,i)=>{const how=['from','new'].find(w=>p.name.startsWith('$'+w+'_')),d=how==='from'?p.domain:p.cells?.domain;return how&&d?[{list:p.name.slice(how.length+2),from:i,how,cap:d[1]}]:[]});
 (function look(x){if(!x||typeof x!=='object')return;
  if(x.k==='let'&&x.into){const from=fn.params.findIndex(p=>p.name===x.into.name&&p.changed&&p.cells?.domain),{name:of,place}=x.into;
   if(from>=0)for(const sign of [1n,-1n]){const l={list:counter_(of,place,sign),from,how:'cell',of,place,sign},[lo,hi]=fn.params[from].cells.domain,cap=sign>0n?hi:lo===null?null:-lo;if(cap!==null&&out.length<8&&!out.some(o=>o.list===l.list)&&steps_of(fn,x,l))out.push({...l,cap})}}
  for(const v of Object.values(x))if(v&&typeof v==='object')look(v)})(body);
 listed.set(body,out);return out;
}
const counter_=(of,place,sign)=>(sign>0n?'+':'-')+of+'['+place+']';
// Tests of an element that a branch then changes, while a variable goes up by a fixed number.
function counted_(body){
 const arrays=new Map(),out=[];
 (function find(x){if(!x||typeof x!=='object')return;if(x.k==='array'&&!x.blank&&x.name)arrays.set(x.name,arrays.has(x.name)?null:x);for(const v of Object.values(x))if(v&&typeof v==='object')find(v)})(body);
 if(!arrays.size)return out;
 const look=stmts=>{for(const s of stmts){
  if(s.k==='if')for(const [branch,yes] of [[s.yes,true],[s.no,false]])for(const [name,op,c] of tests_(s.e)){
   const a=arrays.get(name);if(!a||!alters(branch).has(name))continue;
   const mates=[];(function up(b){for(const x of b){if(x.k==='set'&&x.e.k==='binary'&&x.e.op==='+'&&x.e.a.k==='name'&&x.e.a.name===x.name&&x.e.b.k==='num'&&x.e.b.v===1n)mates.push(x.name);for(const y of [x.body,x.yes,x.no])if(Array.isArray(y))up(y)}})(branch);
   if(!mates.length)continue;
   const how=yes?op:inverse[op],old=out.find(t=>t.name===name&&t.op===how&&t.c===c);
   if(old)old.mates=[...new Set([...old.mates,...mates])];else if(out.length<3)out.push({name,op:how,c,mates:[...new Set(mates)],size:BigInt(a.exact),fill:a.e});
  }
  for(const y of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(Array.isArray(y))look(y);
 }};
 look(body);
 /* deg[v] -= 1; if deg[v] == 0: append(queue, v)
    An element that only falls gets to 0 once. So those above 0 are what can still go into the list.
    With seen[v] += 1; if seen[v] == 2 it is the other way round. */
 const ways=new Map();(function look(x){if(!x||typeof x!=='object')return;if(x.k==='put'&&arrays.get(x.name)){const e=x.e,to=e.k==='binary'&&(e.op==='+'||e.op==='-')&&e.a.k==='index'&&e.a.name===x.name&&e.b.k==='num'&&e.b.v>0n?e.op:null;if(!ways.has(x.name))ways.set(x.name,new Set());ways.get(x.name).add(to)}for(const v of Object.values(x))if(v&&typeof v==='object')look(v)})(body);
 (function look(b,moved){for(const s of b){
  if(s.k==='put')moved=new Set(moved).add(s.name);
  if(s.k==='if'&&out.length<3)for(const [name,op,c] of tests_(s.e)){
   if(op!=='=='||!moved.has(name)||!arrays.get(name))continue;const to=[...ways.get(name)||[]],mates=[];
   (function up(b){for(const x of b){if(x.k==='set'&&x.e.k==='binary'&&x.e.op==='+'&&x.e.a.k==='name'&&x.e.a.name===x.name&&x.e.b.k==='num'&&x.e.b.v===1n)mates.push(x.name);for(const y of [x.body,x.yes,x.no])if(Array.isArray(y))up(y)}})(s.yes);
   if(mates.length)for(const how of ['>','<'])if(to.includes(how==='>'?'-':'+')&&!out.some(t=>t.name===name&&t.op===how&&t.c===c)&&out.length<4)out.push({name,op:how,c,mates:[...new Set(mates)],size:BigInt(arrays.get(name).exact),fill:arrays.get(name).e,scan:true,spots:[],drains:true});
  }
  for(const y of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(Array.isArray(y))look(y,moved);
 }})(body,new Set());
 // while len(stack) > 0: pop(stack) ... The marks that are left and the stack together pay for the trips.
 const pops=new Set();(function find(b){for(const s of b){if(s.k==='while'&&s.e){const said=new Set();(function names(e){if(e.k==='name')said.add(e.name);for(const v of [e.a,e.b])if(v)names(v)})(s.e);
  (function down(b){for(const x of b){if(x.k==='set'&&said.has(x.name)&&x.e.k==='binary'&&x.e.op==='-'&&x.e.a.k==='name'&&x.e.a.name===x.name)pops.add(x.name);for(const y of [x.body,x.yes,x.no])if(Array.isArray(y))down(y)}})(s.body)}for(const y of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(Array.isArray(y))find(y)}})(body);
 for(const t of out)if(t.mates.some(n=>pops.has(n)))t.stack=t.mates.filter(n=>pops.has(n));
 return out;
}
/* Arrays that count how often each value comes, and then say where it goes:
     for x in xs: count[x] += 1
     for v in range(1, 10): count[v] += count[v - 1]
     for x in reversed(xs): count[x] -= 1; out[count[x]] = x
   Such an array goes up or down by 1 in two loops, and what it holds is used as an index.
   caps are the sizes of the arrays that it is used for. */
function sorted_(fn,body){
 const arrays=new Map(),ups=new Map(),keys=new Set(),lets=new Map(),news=new Map(),sizes=new Map(fn.params.filter(p=>p.exact).map(p=>[p.name,BigInt(p.exact)])),caps=new Map(),walk=(x,f)=>{if(!x||typeof x!=='object')return;f(x);for(const v of Object.values(x))if(v&&typeof v==='object')walk(v,f)};
 walk(body,x=>{if(x.k==='array'&&x.name&&x.exact&&!x.blank)arrays.set(x.name,arrays.has(x.name)?null:x);if(x.k==='let'&&x.e?.k==='index')lets.set(x.name,x.e.name);if(x.k==='let'&&x.e)news.set(x.name,x.e)});
 if(!arrays.size)return [];
 for(const [n,a] of arrays)if(a)sizes.set(n,BigInt(a.exact));
 const unit=(name,e)=>e.k==='name'&&news.get(e.name)?.k==='binary'?unit(name,news.get(e.name)):e.k==='binary'&&(e.op==='+'||e.op==='-')&&[[e.a,e.b],...e.op==='+'?[[e.b,e.a]]:[]].some(([a,b])=>a.k==='index'&&a.name===name&&b.k==='num'&&b.v===1n);
 walk(body,x=>{if((x.k==='for'||x.k==='while')&&x.body)for(const s of x.body)if(s.k==='put'&&unit(s.name,s.e)&&arrays.get(s.name))ups.set(s.name,(ups.get(s.name)||new Set()).add(x))});
 walk(body,x=>{const at=x.k==='index'?x:x.k==='put'?x.at:null;if(at?.index)walk(at.index,y=>{const n=y.k==='index'?y.name:y.k==='name'?lets.get(y.name):null,a=n&&n!==at.name&&sizes.get(at.name);if(y.k==='index'&&n!==at.name&&!ups.has(n))keys.add(n);if(a&&arrays.get(n))caps.set(n,(caps.get(n)||new Set()).add(a))})});
 const out=[...caps].filter(([n])=>ups.has(n)).map(([name,c])=>({name,caps:[...c].slice(0,2),counts:ups.has(name)}));
 // One array may hold the counts and another one the places.
 const all=[...new Set(out.flatMap(o=>o.caps))].slice(0,2);
 for(const n of ups.keys())if(out.length&&!out.some(o=>o.name===n))out.push({name:n,caps:all,counts:true});
 if(out.length>4||!out.some(o=>o.caps.length)||!out.some(o=>o.counts))return [];
 out.keys=[...keys].slice(0,4);return out;
}
/* The places of an array that the trips of a for loop go to, one after the other: a * trip + b.
   If the loop changes the array, every change has to be at this place. */
function walks_(s,name,changed){
 let out=null,odd=false;
 (function look(x){if(!x||typeof x!=='object'||odd)return;
  const at=changed?x.k==='put'&&x.name===name&&x.at.index:x.k==='index'&&x.name===name&&x.index;
  if(changed&&x.k==='call'&&(x.changes||[]).some(i=>x.args[i]?.name===name)||x.k==='array'&&x.name===name)odd=true;
  if(at){const w=along_(s,at);if(!w||w[0]!==1n&&w[0]!==-1n){if(changed)odd=true}else if(!out)out=w;else if(changed&&(out[0]!==w[0]||out[1]!==w[1]))odd=true}
  for(const v of Object.values(x))if(v&&typeof v==='object')look(v)})(s.body);
 return odd?null:out;
}
// a * trip + b, if that is what e is.
function along_(s,e){
 if(e.k==='num')return [0n,e.v];
 if(e.k==='name'){const p=placed_(s).find(([n])=>n===e.name);return p?[p[1],p[1]*s.start+p[2]]:null}
 if(e.k!=='binary'||e.op!=='+'&&e.op!=='-')return null;
 const a=along_(s,e.a),b=along_(s,e.b);return a&&b?e.op==='+'?[a[0]+b[0],a[1]+b[1]]:[a[0]-b[0],a[1]-b[1]]:null;
}
// The names that a trip of a for loop gives to places: its own, and let v = a * trip + b.
const placed_=s=>[[s.name,1n,0n],...s.body.flatMap(x=>{
 if(x.k!=='let'||x.e.k!=='binary'||x.e.op!=='+'&&x.e.op!=='-')return [];
 const {op,a,b}=x.e,by=e=>e.k==='name'&&e.name===s.name?1n:e.k==='binary'&&e.op==='*'?e.a.k==='name'&&e.a.name===s.name&&e.b.k==='num'?e.b.v:e.b.k==='name'&&e.b.name===s.name&&e.a.k==='num'?e.a.v:0n:0n;
 return b.k==='num'&&by(a)?[[x.name,by(a),op==='+'?b.v:-b.v]]:a.k==='num'&&by(b)?[[x.name,op==='+'?by(b):-by(b),a.v]]:[];
})];
const same_poly=(p,q)=>p.c===q.c&&p.t.size===q.t.size&&[...p.t].every(([m,a])=>q.t.get(m)===a);
const both_=(a,b)=>{for(const t of b){const old=!t.sum&&a.find(x=>x.name===t.name&&x.op===t.op&&x.c===t.c);if(old){old.scan=true;old.spots=t.spots}else a.push(t)}return a};
/* while keys[i] != -1 and keys[i] != x: i = (i + 1) % 64
   The tests of an element that each trip needs, and the variable that says where it is. Only what
   and joins counts: with or, the loop can go on without it. by is the step, if the source has a
   remainder. Otherwise the paths through the body have to show it. */
function ring_(s){
 if(s.k!=='while'||!s.e)return [];
 const out=[],need=e=>{if(e.k==='logic'){if(e.op==='and'){need(e.a);need(e.b)}return}const at=[e.a,e.b].find(x=>x?.k==='index');if(at?.index.k!=='name')return;for(const [name,op,c] of tests_(e))out.push({name,op,c,i:at.index.name})};need(s.e);
 const sets=[];(function look(b){for(const x of b){if(x.k==='set')sets.push(x);for(const y of [x.body,x.yes,x.no,...(x.arms||[]).map(a=>a.body)])if(y)look(y)}})(s.body);
 // break is written as going = 0, and the test asks for going == 1.
 const flags=new Map();(function look(e){if(e.k==='logic'){if(e.op==='and'){look(e.a);look(e.b)}}else if(e.k==='binary'&&e.op==='=='&&e.a.k==='name'&&e.b.k==='num')flags.set(e.a.name,e.b.v)})(s.e);
 // Does every way through the body change i once, or else leave the loop?
 const once=i=>{
  let odd=false;const go=(b,ways)=>{for(const x of b){
   if(x.k==='return')return [];
   if(x.k==='if'){const from=ways.map(w=>({...w,off:new Set(w.off)}));ways=[...go(x.yes,ways),...go(x.no,from)];if(ways.length>64)odd=true}
   else if(x.body||x.arms){const w=writes(x.body||x.arms.flatMap(a=>a.body));if(w.has(i)||[...flags.keys()].some(f=>w.has(f)))odd=true}
   else if(x.k==='set'&&x.name===i)for(const w of ways)w.n++;
   else if(x.k==='set'&&flags.has(x.name))for(const w of ways)if(x.e.k==='num'&&x.e.v!==flags.get(x.name))w.off.add(x.name);else w.off.delete(x.name);
   if(odd)return ways;
  }return ways};
  const ways=go(s.body,[{n:0,off:new Set()}]);return !odd&&ways.every(w=>w.n===1||w.off.size>0);
 };
 return out.flatMap(t=>{
  const own=sets.filter(x=>x.name===t.i);if(!own.length)return [];
  const x=own[0],by=own.length===1&&once(t.i)&&x.e.k==='binary'&&x.e.op==='%'&&x.e.b.k==='num'&&step_(x.e.a,t.i);
  if(by!==false&&by!==null&&by!==undefined)return [{...t,by,size:x.e.b.v}];
  return own.some(x=>x.e.k==='num')?[{...t,by:null,size:null}]:[];
 });
}
// i + 1, 1 + i, i + 64 - 1: what is added to i. null if it is anything else.
function step_(e,i){
 if(e.k==='name')return e.name===i?0n:null;
 if(e.k!=='binary'||e.op!=='+'&&e.op!=='-')return null;
 if(e.b.k==='num'){const a=step_(e.a,i);return a===null?null:e.op==='+'?a+e.b.v:a-e.b.v}
 if(e.op==='+'&&e.a.k==='num'){const b=step_(e.b,i);return b===null?null:b+e.a.v}
 return null;
}
/* Arrays whose elements add up to something that the rest of the function relies on, such as
     for x in xs: count[x] += 1
     for v in range(100): for i in range(count[v]): append(out, v)
   The list gets as many elements as the counts add up to. And arrays of marks in which a loop
   looks for one that is left:
     for v in range(12): if not used[v] and ...: u = v */
function gathered_(fn,body){
 const arrays=new Map(),out=[],walk=(x,f)=>{if(!x||typeof x!=='object')return;f(x);for(const v of Object.values(x))if(v&&typeof v==='object')walk(v,f)},some=(x,f)=>{let r=false;walk(x,y=>{r||=!!f(y)});return r};
 for(const p of fn.params)if(p.type!=='int'&&!p.changed&&!String(p.type).startsWith('text'))arrays.set(p.name,{given:true});
 walk(body,x=>{if(x.k==='array'&&x.name&&!x.blank)arrays.set(x.name,arrays.has(x.name)?null:x)});
 if(![...arrays.values()].some(Boolean))return out;
 const loops=[];walk(body,x=>{if(x.k==='for'||x.k==='while')loops.push(x)});if(!loops.length)return out;
 const scans=new Map();
 for(const s of loops){
  const gone=alters(s.body),v=s.k==='for'?new Set(placed_(s).map(x=>x[0])):writes(s.body);
  for(const [name,a] of arrays)if(a&&!gone.has(name)&&(s.from===name||some([s.e,s.body],x=>x.k==='index'&&x.name===name&&x.index.k==='name'&&v.has(x.index.name))))scans.set(name,[...scans.get(name)||[],s]);
 }
 const v_=s=>s.k==='for'?new Set(placed_(s).map(x=>x[0])):writes(s.body);
 for(const [name,list] of scans){
  const mark=([n,op,c],spots)=>{if(n!==name||out.length>2)return;const old=out.find(t=>t.name===n&&t.op===op&&t.c===c);if(old)old.spots=[...new Set([...old.spots||[],...spots])].slice(0,3);else out.push({name,op,c,mates:[],scan:true,spots:spots.slice(0,3),size:BigInt(arrays.get(name).exact),fill:arrays.get(name).e})};
  const a=arrays.get(name),adds=s=>some(s.body,x=>x.k==='set'&&x.e.k==='binary'&&'+-'.includes(x.e.op)&&x.e.a.k==='name'&&x.e.a.name===x.name),puts=[];
  if(!a.given)walk(body,x=>{if(x.k==='put'&&x.name===name)puts.push(x.e)});
  const own=puts.filter(e=>e.k==='binary'&&'+-'.includes(e.op)&&some(e,x=>x.k==='index'&&x.name===name)),adders=list.filter(adds);
  if(out.length<2&&(a.given?adders.length>1:own.length&&adders.length)){
   const mates=[];for(const s of loops)if(alters(s.body).has(name))for(const n of writes(s.body))if(!mates.includes(n)&&mates.length<3&&n[0]!=='$')mates.push(n);
   out.push({name,sum:true,scan:true,op:'+',c:0n,mates,size:a.given?null:BigInt(a.exact),fill:a.given?null:a.e,steps:[...new Set(own.map(e=>e.b.k==='num'?e.op==='+'?e.b.v:-e.b.v:e.a.k==='num'&&e.op==='+'?e.a.v:null).filter(k=>k!==null))].slice(0,2)});
  }
  // A search for one that is left: a name gets the place, or a constant.
  if(!a.given&&puts.length&&puts.every(e=>e.k==='num'))for(const s of list)walk(s.body,x=>{
   if(x.k!=='if')return;const spots=[];walk([x.yes,x.no],y=>{if(y.k==='set'&&(y.e.k==='name'&&v_(s).has(y.e.name)||y.e.k==='num')&&!spots.includes(y.name))spots.push(y.name)});if(!spots.length)return;
   for(const t of tests_(x.e))mark(t,spots)
  });
  // Or the loop stops at it: while used[i]: i += 1
  if(!a.given&&puts.length&&puts.every(e=>e.k==='num'))for(const s of list)if(s.k==='while')for(const [n,op,c] of tests_(s.e))mark([n,inverse[op],c],[]);
  // Or it goes round the array until it finds one, as in a hash table.
  if(!a.given)for(const s of list)for(const {name:n,op,c} of ring_(s))if(n===name){mark([n,inverse[op],c],[]);const t=out.find(t=>t.name===n&&t.op===inverse[op]&&t.c===c);if(t)t.ring=true}
 }
 return out;
}
/* Execute the function over symbolic integers, one entry per path. */
/* An analysis that runs out of effort starts again: without the guesses about running totals, then
   with four times the effort, and so on (see the end of examine). A build asks about the same
   function many times, with other ranges. fn.step says which attempt worked for the version
   before, and what it took, so this one starts there. It is only a place to start: everything
   is proved again. */
function analyze(fn,body,decl,output){
 const step=fn.step;if(!step||fn.probe||fn.risk||fn.pace||fn.brief||fn.shares)return examine(fn,body,decl,output);
 const [brief,shares,took]=step,old=fn.effort,most=old||limits.work,large=Math.max(most,old?600000:4*limits.work),need=took*5/4;
 fn.step=null;fn.brief=brief;fn.only=brief;
 if(shares||need>large){fn.shares=limits.work/2;fn.effort=Math.max(old||0,8*limits.work)}else if(need>most)fn.effort=large;
 try{return examine(fn,body,decl,output)}finally{fn.effort=old;fn.brief=fn.only=false;delete fn.shares;fn.step=step}
}
// How many loops follow each other here? What is inside a loop does not count.
const loops_=b=>b.reduce((n,s)=>n+(['while','for','forever'].includes(s.k)?1:[s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)].reduce((m,x)=>x?m+loops_(x):m,0)),0);
function examine(fn,body,decl,output){
 const begun_=!!fn.begun;   // the answers are asked for later, when this is over
 let work=0,serial=0;
 let most=fn.probe?.effort??fn.effort??limits.work;
 const spend=n=>{if((work+=n)>most)throw new GiveUp()};spend.room=()=>most-work;
 const fresh=()=>atom('v'+serial++);
 const marks={wanes:new Map(),pacts:new Map(),room:new Map(),less:new Map(),lifts:new Map(),cells:new Map(),safe:new Map(),fits:new Map(),stops:new Map(),holds:new Map(),never:new Map(),calls:new Map(),sites:[],arrive:[],pace:new Map()};
 // Why each loop halts or never does, in terms of source variables.
 const why=new Map();
 /* Examples of a path: numbers for its unknowns with which all its facts are true. v holds the
    numbers, n is how many facts were tested, and mine says that no other path shares v. A
    product has the value that its factors give. */
 const lend=p=>{for(const m of p.models||[])m.mine=false;return p.models?.map(m=>({...m}))};
 const worth_=(v,m)=>{const x=v.get(m);if(x!==undefined||!m.includes('*'))return x;let r=1n;for(const f of factors(m)){const y=v.get(f);if(y===undefined)return undefined;r*=y}return r};
 function weigh(v,p){let s=p.c;for(const [m,a] of p.t){const x=worth_(v,m);if(x===undefined)return undefined;s+=a===1n?x:a*x}return s}
 // Is f true in this example? An unknown that is new here gets a number that makes it true.
 function fit(e,f){
  let s=f.c,free=null,k=0n;
  const set=(m,x)=>{if(!e.mine){e.v=new Map(e.v);e.mine=true}e.v.set(m,x)};
  for(const m of f.t.keys())if(m.includes('*'))for(const x of factors(m))if(!e.v.has(x))set(x,1n);
  for(const [m,a] of f.t){const x=worth_(e.v,m);if(x!==undefined)s+=a*x;else{if(free!==null)set(free,0n);free=m;k=a}}
  if(free!==null){const x=s>=0n?0n:k>0n?-floorDiv(s,k):floorDiv(s,-k);set(free,x);s+=k*x}
  return s>=0n;
 }
 function examples(path){
  if(!path.models)return path.models=[];
  const n=path.facts.length;let lost=false;
  for(const e of path.models)while(e.n<n)if(!fit(e,path.facts[e.n++])){e.n=Infinity;lost=true}
  return lost?path.models=path.models.filter(e=>e.n!==Infinity):path.models;
 }
 let turn=0;
 // The last elimination found no contradiction in system. Is there an example for the whole path?
 function remember(path,system){
  const at=witness&&example(witness,turn++);witness=null;if(!at)return;
  const old=path.models?.[0],e={v:new Map(old?.v),n:0,mine:true};
  for(const f of system)for(const m of f.t.keys())for(const x of factors(m))e.v.set(x,at.get(number(x))??0n);
  while(e.n<path.facts.length)if(!fit(e,path.facts[e.n++]))return;
  path.models.unshift(e);if(path.models.length>6)path.models.pop();
 }
 function refuted(path,p){
  let all=examples(path);
  // No example is left, so look for one that fits all facts.
  if(!all.length&&path.sought!==path.facts.length){path.sought=path.facts.length;const system=[...path.facts,...products(path.facts)];if(!infeasible(system,()=>{})&&witness)remember(path,system);all=path.models}
  for(let i=0;i<all.length;i++){const x=weigh(all[i].v,p);if(x!==undefined&&x<0n){if(i)all.unshift(...all.splice(i,1));return true}}
  return false;
 }
 const fork=p=>({vars:new Map(p.vars),facts:p.facts.slice(),dead:p.dead,models:lend(p),reads:p.reads&&new Map(p.reads),open:p.open&&new Map(p.open),...bound_(p)});
 const bound_=p=>sorts.length?{owed:p.owed,ver:p.ver,whole:p.whole,told:p.told}:{};
 /* A program that marks what it has seen, such as
      if dist[v] < 0: dist[v] = ...; append(queue, v)
    puts each place into the queue once. To prove that, count the elements that pass the test:
    each append makes one fewer, so the length of the queue plus this count never grows.
    tallies lists such tests, with the variables that go up next to the change. path.open holds
    the counts, and path.reads what was read from these arrays since they last changed. */
 const marked=visited(fn,body),tallies=[...fn.probe?gathered_(fn,body).filter(t=>t.ring):fn.pace?both_(counted_(body).filter(t=>t.stack),gathered_(fn,body).filter(t=>t.sum||t.ring)):both_(counted_(body),gathered_(fn,body)),...marked],least_=new Map(),sorts=fn.probe||fn.pace?[]:sorted_(fn,body),sorted=new Set(sorts.map(x=>x.name));
 for(const {name} of sorts)if(!tallies.some(t=>t.sum&&t.name===name)){const a=(function find(x){if(!x||typeof x!=='object')return null;if(x.k==='array'&&x.name===name)return x;for(const v of Object.values(x))if(v&&typeof v==='object'){const r=find(v);if(r)return r}return null})(body);tallies.push({name,sum:true,scan:true,op:'+',c:0n,mates:[],size:BigInt(a.exact),fill:a.e,steps:[1n]})}
 // What this function asks of its callers and promises them (see rooms). Whatever failed before is left out.
 const kinds_=fn.pact?.length?rooms(fn,body,output):[],pacts=lists_(fn,body).flatMap(x=>{const k=fn.pact?.find(([n])=>n===x.list)?.[1],kind=kinds_[k];if(!kind)return [];const on=w=>!fn.unpacted?.includes(w+' '+x.list);return [{...x,kind,pre:!!Object.keys(kind).length&&on('pre'),top:!!Object.keys(kind).length&&on('top'),low:on('low'),high:on('high')}]});
 // The arrays of marks and the lengths that such a function is called with, here.
 const taken=[],follow=(name,t,mate)=>{const old=tallies.find(x=>!x.sum&&x.name===name&&x.op===t.op&&x.c===t.c);if(old){if(!old.mates.includes(mate))old.mates=[...old.mates,mate];return}const p=fn.params.find(p=>p.name===name),a=!p&&blocks_.get(name);if(p?p.changed&&p.exact:a)tallies.push({name,op:t.op,c:t.c,mates:[mate],size:BigInt((p||a).exact),...p?{outer:true}:{fill:a.e}})},blocks_=new Map();
 /* A counter is an element of an array, always the same one. Here it is a variable of its own, so
    that loops and branches are looked at for what holds of it. */
 const spots_=new Map(),spot_of=(name,k)=>'$at_'+name+'_'+k,watch=(name,place)=>{const old=spots_.get(name)||[];if(!old.includes(place))spots_.set(name,[...old,place])},cells_of=new Map(fn.params.map(p=>[p.name,p.cells]));
 for(const j of pacts){if(j.how==='cell')watch(j.of,j.place);if(j.kind.at!==undefined)follow(fn.params[j.kind.at].name,j.kind,j.how==='cell'?spot_of(j.of,j.place):'$len_'+j.list);if(j.how==='new')taken.push(fn.params[j.from].name)}
 const calls_=[];(function look(x){if(!x||typeof x!=='object')return;if(x.k==='array'&&!x.blank&&x.name)blocks_.set(x.name,blocks_.has(x.name)?null:x);if(x.k==='call'&&!calls_.includes(x))calls_.push(x);for(const v of Object.values(x))if(v&&typeof v==='object')look(v)})(body);
 const pacts_=e=>e.name===fn.name?pacts:e.changes&&output(e.name)?.pacts||[];
 for(const e of calls_)for(const j of pacts_(e)){const a=j.kind.at!==undefined&&e.args[j.kind.at];if(j.how==='cell')watch(e.args[j.from].name,j.place);if(a&&a.k==='name')follow(a.name,j.kind,j.how==='cell'?spot_of(e.args[j.from].name,j.place):'$len_'+e.args[e.name===fn.name?fn.params.findIndex(p=>p.name===j.list):j.of_].name);if(j.how==='new')taken.push(e.args[j.from].name)}
 for(const n of spots_.keys())if(blocks_.get(n))cells_of.set(n,blocks_.get(n).cells);
 const spots=[...spots_].flatMap(([n,ks])=>ks.map(k=>spot_of(n,k))),counter=(p,name,j)=>{const v=p.vars.get(spot_of(name,j.place))?.poly;return v&&scale(v,j.sign)};
 // It may hold anything that its type allows.
 const vague=(p,name,k,v)=>{const d=cells_of.get(name)?.domain;p.vars.set(spot_of(name,k),{poly:v||describe(p,fresh(),{lo:d?.[0],hi:d?.[1]}),p:d&&{type:'int',domain:d}})};
 const watched=new Set([...tallies.map(t=>t.name),...taken,...spots_.keys(),...sorts.keys instanceof Array?sorts.keys:[]]);
 for(const t of tallies){const low=t.fill?.k==='num'?t.fill.v:null;if(low!==null&&!fn.unfloored?.includes(t.name))least_.set(t.name,low)}
 const passes=(p,t,v)=>{
  const d=shift(v,-t.c),up=k=>prove(p,shift(d,-k)),down=k=>prove(p,shift(scale(d,-1n),-k));
  switch(t.op){
   case '<':return down(1n)?true:up(0n)?false:null;
   case '<=':return down(0n)?true:up(1n)?false:null;
   case '>':return up(1n)?true:down(0n)?false:null;
   case '>=':return up(0n)?true:down(1n)?false:null;
   case '==':return up(0n)&&down(0n)?true:up(1n)||down(1n)?false:null;
   default:return up(0n)&&down(0n)?false:up(1n)||down(1n)?true:null;
  }
 };
 // A part of the elements, or their sum: x is what the elements of t come to.
 const lowest=(p,t)=>{const a=p.vars.get(t.name)?.cells?.[0],b=least_.get(t.name);return a===undefined||a===null?b:b===undefined?a:a>b?a:b};
 const count_=(p,t,x)=>{
  p.open.set(t,x);
  if(!t.sum){know(p,x);know(p,sub(t.of&&p.open.get(t.of)||constant((t.of||t).size),x));return x}
  const low=lowest(p,t);if(low!==undefined&&low>=0n){know(p,x);if(t.of&&!t.orig&&p.open.has(t.of))know(p,sub(p.open.get(t.of),x))}
  if(!t.of){const len=p.vars.get(t.name)?.len,high=p.vars.get(t.name)?.cells?.[1];if(len&&low!==undefined)know(p,sub(x,scale(len,low)));if(len&&high!==undefined&&high!==null)know(p,sub(scale(len,high),x))}
  return x;
 };
 /* Facts about an array that counts how often each value comes, and about the places that such an
    array says. # is how many of the places from .. to - 1 of src hold the value v (after what text and c do to it):
      least   a[v] >= #           for lo <= v < hi
      most    a[v] + # <= cap     for lo <= v < hi
    src is null in a fact without #. src is meant as it was in version ver. Places.lean has the proofs. */
 const origins=new Map(),spelled=new Map(),amounts=new Map();let versions=0;
 const eq_=(p,x,y)=>{const d=sub(x,y);return isConst(d)?d.c===0n:prove(p,d)&&prove(p,scale(d,-1n))};
 const version=(p,name)=>p.ver?.get(name)||0,renew=(p,name)=>{if(!sorts.length)return;p.ver=new Map(p.ver).set(name,++versions);if(p.whole?.has(name)){p.whole=new Map(p.whole);p.whole.delete(name)}};
 // Which element of which array does a number come from, and what was done to it?
 const born=(v,o)=>{if(v.c===0n&&v.t.size===1){const [[m,a]]=v.t;if(a===1n&&!m.includes('*')&&!origins.has(m))origins.set(m,o)}return v};
 const keyed=v=>{
  let o=null;const parts=[];if(!v)return null;
  for(const [m,a] of v.t){const fs=[];for(const x of factors(m)){const q=origins.get(x);if(!q){fs.push(x);continue}if(o&&(o.src!==q.src||o.ver!==q.ver||!same_poly(o.at,q.at)))return null;o=q;fs.push('('+q.text+')')}parts.push(fs.sort().join('*')+':'+a)}
  return o&&{src:o.src,ver:o.ver,at:o.at,text:parts.sort().join(' '),c:v.c};
 };
 const element=(p,v,name,i)=>sorts.length&&i&&!sorted.has(name)?born(v,{src:name,ver:version(p,name),at:i,text:'x'}):v;
 const worked=(op,a,b,v)=>{if(sorts.length&&v){const k=keyed(a),l=keyed(b);if(k&&!l)born(v,{...k,text:'['+k.text+' '+k.c+' '+op+' '+terms(b)+' '+b.c+']'})}return v};
 const nil=constant(0n),same_fact=(f,g)=>f.a===g.a&&f.kind===g.kind&&f.src===g.src&&f.ver===g.ver&&f.text===g.text&&f.c===g.c&&f.cap===g.cap,ends_=['from','to','lo','hi'];
 // f follows from g: the same elements are counted, and all places of f are among those of g.
 const holds_=(p,f,g)=>same_fact(f,g)&&eq_(p,f.from,g.from)&&eq_(p,f.to,g.to)&&prove(p,sub(f.lo,g.lo))&&prove(p,sub(g.hi,f.hi));
 const amount=(p,f,i)=>{
  if(f.src===null||same_poly(f.from,f.to))return nil;
  const say=q=>terms(q)+' '+q.c,key=[f.src,f.ver,f.text,say(f.from),say(f.to)].join('|'),v=shift(i,-f.c);if(!amounts.has(key))amounts.set(key,[]);
  // The same value under another name counts the same elements.
  const all=amounts.get(key);let x=(all.find(([w])=>same_poly(w,v))||all.slice(-6).find(([w])=>eq_(p,w,v)))?.[1];if(!x)all.push([v,x=fresh()]);
  if(!p.facts.some(g=>g.t.size===1&&g.c===0n&&[...x.t.keys()].every(m=>g.t.get(m)===1n))){know(p,x);know(p,sub(sub(f.to,f.from),x))}return x;
 };
 const covers=(p,f,i)=>prove(p,sub(i,f.lo))&&prove(p,shift(sub(f.hi,i),-1n)),beyond=(p,f,i)=>prove(p,shift(sub(f.lo,i),-1n))||prove(p,sub(i,f.hi)),some_=(p,f)=>prove(p,shift(sub(f.to,f.from),-1n));
 const touches=(f,k)=>!!k&&f.src===k.src&&f.ver===k.ver&&f.text===k.text&&f.c===k.c;
 // v was read at place i of name.
 const met=(p,name,i,v)=>{
  const k=keyed(i);
  for(const f of p.owed||[])if(f.a===name){
   const tag=[f.kind,f.src,f.ver,f.text,f.c,f.cap,terms(f.from),f.from.c,terms(f.to),f.to.c,terms(i),i.c,terms(v),v.c].join('|');if(p.told?.has(tag)||!covers(p,f,i))continue;p.told=new Set(p.told).add(tag);
   const n=amount(p,f,i);if(touches(f,k)&&prove(p,sub(k.at,f.from))&&prove(p,shift(sub(f.to,k.at),-1n)))know(p,shift(n,-1n));
   know(p,f.kind==='least'?sub(v,n):shift(sub(scale(v,-1n),n),f.cap));
  }
  return v;
 };
 // The element at place i, if something is known about it.
 const look=(p,name,i)=>{
  const key=place_(name,i),v=p.reads?.get(key);if(v||!sorted.has(name))return v;
  spelled.set(key,i);const w=p.whole?.get(name);if(w)return w;
  for(const [k,x] of p.reads||[])if(k.startsWith(name+' ')&&spelled.has(k)&&eq_(p,spelled.get(k),i)){p.reads.set(key,x);return x}
 };
 const glance=(p,name,i)=>{
  let v=look(p,name,i);if(!v){v=fresh();const a=p.vars.get(name),low=least_.get(name);if(a?.cells)describe(p,v,{lo:a.cells[0],hi:a.cells[1]});if(low!==undefined)know(p,shift(v,-low));spelled.set(place_(name,i),i);(p.reads??=new Map()).set(place_(name,i),v)}
  return met(p,name,i,v);
 };
 // Place i of name held old and now holds now.
 const settled=(p,name,i,old,now)=>{
  if(!sorted.has(name))return;
  if(p.whole?.has(name)){p.whole=new Map(p.whole);p.whole.delete(name)}
  if(!i||!old||!now){p.owed=(p.owed||[]).filter(f=>f.a!==name);return}
  spelled.set(place_(name,i),i);
  const d=sub(now,old),k=keyed(i),out=[],plus=(f,x)=>out.push({...f,...x}),rises=n=>prove(p,shift(d,-n)),falls=n=>prove(p,shift(scale(d,-1n),-n)),narrow=f=>{if(eq_(p,i,f.lo))plus(f,{lo:shift(f.lo,1n)});else if(eq_(p,i,shift(f.hi,-1n)))plus(f,{hi:shift(f.hi,-1n)})};let grew=false;
  for(const f of p.owed||[]){
   if(f.a!==name){out.push(f);continue}
   const away=beyond(p,f,i),own=touches(f,k),first_=own&&some_(p,f)&&eq_(p,k.at,f.from),last_=own&&!first_&&some_(p,f)&&eq_(p,k.at,shift(f.to,-1n)),fewer=first_?{from:shift(f.from,1n)}:last_?{to:shift(f.to,-1n)}:null;
   if(f.kind==='least'){
    if(own&&(away||rises(1n))){if(eq_(p,k.at,f.to)){grew=true;plus(f,{to:shift(f.to,1n)});continue}if(eq_(p,k.at,shift(f.from,-1n))){grew=true;plus(f,{from:shift(f.from,-1n)});continue}}
    if(away||rises(0n))out.push(f);else if(fewer&&rises(-1n))plus(f,fewer);else narrow(f);
   }else if(away||falls(0n))out.push(f);else if(fewer&&falls(-1n))plus(f,fewer);
   else if(prove(p,shift(sub(scale(now,-1n),amount(p,f,i)),f.cap)))out.push(f);else if(eq_(p,i,f.lo))narrow(f);else if(prove(p,sub(i,f.lo))&&prove(p,sub(f.hi,i)))plus(f,{hi:i});
  }
  // The first one of its kind. Before it, there was nothing to count.
  const low=lowest(p,{name}),size=p.vars.get(name)?.len;
  if(k&&!grew&&size&&low!==undefined&&low>=0n&&out.length<8&&rises(1n)&&!out.some(f=>f.a===name&&f.kind==='least'&&touches(f,k)))out.push({a:name,src:k.src,ver:k.ver,text:k.text,c:k.c,kind:'least',cap:null,from:k.at,to:shift(k.at,1n),lo:nil,hi:size});
  p.owed=out;
 };
 // One place more for which a claim of the second kind holds.
 const stretch=p=>{
  if(p.owed?.length)p.owed=p.owed.map(f=>{
   if(f.kind!=='most')return f;
   // A new array holds the same everywhere.
   const fill=p.whole?.get(f.a),all=p.vars.get(f.a)?.len;if(fill&&all&&prove(p,sub(all,f.hi))&&prove(p,shift(sub(scale(fill,-1n),f.src===null?nil:sub(f.to,f.from)),f.cap))&&(f.src===null||prove(p,sub(f.to,f.from))))return {...f,hi:all};
   for(let n=0;n<2;n++){
    const size=p.vars.get(f.a)?.len;if(!size||!prove(p,shift(sub(size,f.hi),-1n)))break;look(p,f.a,f.hi);
    // The last places are often met by their numbers.
    if(isConst(size)&&!isConst(f.hi))for(const k of [1n,2n])if(size.c>=k&&eq_(p,f.hi,constant(size.c-k)))look(p,f.a,constant(size.c-k));
    const at=[...p.reads||[]].filter(([k])=>k.startsWith(f.a+' ')&&spelled.has(k)&&eq_(p,spelled.get(k),f.hi));
    if(!at.some(([k,v])=>prove(p,shift(sub(scale(v,-1n),amount(p,f,spelled.get(k))),f.cap)))&&!(p.whole?.has(f.a)&&prove(p,shift(sub(scale(p.whole.get(f.a),-1n),amount(p,f,f.hi)),f.cap))))break;
    f={...f,hi:shift(f.hi,1n)};
   }
   return f;
  });
  return p;
 };
 // Claims of the second kind that a loop may build up, place by place. At the start they speak of no place.
 const hoped=(p,altered)=>{
  const out=p.owed||[],add_=f=>{if(out_.length<12&&!out_.some(g=>same_fact(f,g)))out_.push(f)},out_=[...out];
  for(const {name,caps} of sorts)if(altered.has(name)&&p.vars.get(name)?.len)for(const cap of caps){
   add_({a:name,src:null,ver:0,text:'',c:0n,kind:'most',cap,from:nil,to:nil,lo:nil,hi:nil});
   for(const f of out)if(f.kind==='least'&&f.src!==null)for(const c of [f.c,f.c-1n])add_({...f,a:name,c,kind:'most',cap,lo:nil,hi:nil});
  }
  p.owed=out_;return p;
 };
 // An array may have changed anywhere: nothing is known about its elements and their number.
 const forget=(p,name)=>{if(sorts.length){renew(p,name);p.owed=p.owed?.filter(f=>f.a!==name)}for(const k of [...p.reads?.keys()||[]])if(k.startsWith(name+' '))p.reads.delete(k);for(const k of spots_.get(name)||[])vague(p,name,k);for(const t of tallies)if(t.name===name&&p.open?.has(t))count_(p,t,fresh())};
 // The element that held old now holds now.
 function swap(p,name,key,old,now,log){
  const next=[],at_=key&&/^\S+ (-?\d+) $/.exec(key)?.[1];
  for(const k of spots_.get(name)||[])if(at_===undefined||at_===null||at_===String(k))vague(p,name,k,at_===String(k)?now:null);
  for(const t of tallies)if(t.name===name&&p.open?.has(t)){
   if(t.sum){next.push([t,old&&now?add(sub(p.open.get(t),old),now):fresh()]);continue}
   const n=p.open.get(t),was=prove(p,shift(n,-t.size))?true:old?passes(p,t,old):null,is=now?passes(p,t,now):null;
   if(was===null||is===null||!now){
    const x=fresh(),low=is===true?0n:-1n,high=is===false?0n:1n;know(p,shift(sub(x,n),-low));know(p,shift(sub(n,x),high));next.push([t,x]);if(t.given&&high>0n&&log)mark('lifts',t,false,log);
   }else{next.push([t,shift(n,BigInt(is)-BigInt(was))]);if(t.given&&is&&!was&&log)mark('lifts',t,false,log)}
  }
  // What another place held is still there, and so is a value that is written again.
  const [,c,...rest]=key?key.split(' '):[],other=k=>{const [,d,...r]=k.split(' ');if(d!==c&&r.join(' ')===rest.join(' '))return true;const x=sorted.has(name)&&spelled.get(k),y=x&&spelled.get(key);return !!y&&(prove(p,shift(sub(x,y),-1n))||prove(p,shift(sub(y,x),-1n)))};
  for(const [k,v] of [...p.reads||[]])if(k.startsWith(name+' ')&&!(key&&other(k))&&!(now&&same_poly(v,now)))p.reads.delete(k);
  if(key&&now)(p.reads??=new Map()).set(key,now);
  for(const [t,x] of next)count_(p,t,x);
 }
 // A path is dead once it has made a call that never returns.
 const live=ps=>ps.filter(p=>!p.dead);
 const always={k:'binary',op:'==',a:{k:'num',v:0n},b:{k:'num',v:0n}};
 const cases=fn.probe?.cell||[],ran=new Set();
 const seen=new Map();
 function read(name,i){
  const key=name+' '+i.c+' '+terms(i);
  if(!seen.has(key))seen.set(key,fresh());
  return seen.get(key);
 }
 const know=(path,p)=>{if(!isConst(p)||p.c<0n)path.facts.push(p)};
 const describe=(path,v,x)=>{
  if(x.lo!==null&&x.lo!==undefined)know(path,shift(v,-x.lo));
  if(x.hi!==null&&x.hi!==undefined)know(path,shift(scale(v,-1n),x.hi));
  return v;
 };
 // The numbers that can only be one: x >= 5 and x <= 5.
 function pinned(system){
  const lo=new Map(),out=new Map();
  for(const f of system)if(f.t.size===1){const [[m,a]]=f.t;if(a===1n&&!(lo.get(m)>=-f.c))lo.set(m,-f.c)}
  if(lo.size)for(const f of system)if(f.t.size===1){const [[m,a]]=f.t;if(a===-1n&&lo.get(m)===f.c)out.set(m,f.c)}
  return out;
 }
 function products(system){
  const extra=[],seen=new Set();let pins=null;
  for(const f of system)for(const m of f.t.keys()){
   if(seen.has(m)||!m.includes('*'))continue;
   seen.add(m);const f=factors(m);pins??=pinned(system);
   // 0 * y is 0 and 5 * y is a multiple of y, even if nothing is known about y.
   const pin=pins.size?f.findIndex(x=>pins.has(x)):-1;
   if(pin>=0){const rest=f.filter((_,i)=>i!==pin).join('*'),d=sub(atom(m),scale(atom(rest),pins.get(f[pin])));extra.push(d,scale(d,-1n))}
   if(f.length%2===0&&f.every((x,i)=>x===f[i^1])){
    // The square of an integer is at least its magnitude.
    const root=atom(f.filter((_,i)=>i%2===0).join('*')),sq=atom(m);
    extra.push(sq,sub(sq,root),add(sq,root));
   }
  }
  return extra;
 }
 // The limits of every unknown, passed on from fact to fact for a few rounds.
 const known=new WeakMap();
 function reach(system){
  if(known.has(system))return known.get(system);
  const out=new Map(),get=(m,i)=>out.get(m)?.[i]??null;known.set(system,out);
  for(let round=0,grew=true;grew&&round<4;round++){
   grew=false;spend(system.length);
   for(const f of system)if(f.t.size<=4)for(const [m,a] of f.t){
    // a*m >= -c - (the most that the others add up to)
    let most=f.c;for(const [n,b] of f.t)if(n!==m){const v=get(n,b>0n?1:0);if(v===null){most=null;break}most+=b*v}
    if(most===null)continue;
    const i=a>0n?0:1,k=a>0n?-floorDiv(most,a):floorDiv(most,-a),old=get(m,i);
    if(old===null||(i?k<old:k>old)){const s=out.get(m)||[null,null];s[i]=k;out.set(m,s);grew=true}
   }
  }
  return out;
 }
 function edge(system,m,side){
  // Best constant bound of one unknown, by bisection over a small window.
  const x=atom(m);let best=null;
  // A fact about this unknown alone gives a bound at once.
  for(const f of system)if(f.t.size===1&&f.t.get(m)===BigInt(side)){const k=side>0?-f.c:f.c;if(best===null||(side>0?k>best:k<best))best=k}
  if(best!==null&&(side>0?best>=2n:best<=-1n))return best;
  // Or facts that lead to it step by step, such as t = i, i < n and n <= 1000.
  const far=reach(system).get(m)?.[side>0?0:1]??null;if(far!==null&&(best===null||(side>0?far>best:far<best)))best=far;
  if(best!==null&&(side>0?best>=2n:best<=-1n))return best;
  for(const k of side>0?[2n,1n,0n,-1n]:[-1n,0n,1n,2n]){
   const no=side>0?shift(scale(x,-1n),k-1n):shift(x,-k-1n);
   if(best!==null&&(side>0?k<=best:k>=best))break;
   if(infeasible([...system,no],spend)){best=k;break}
  }
  return best;
 }
 let asked=null;
 function impossible(facts,goal){
  let system=related(facts,goal);system.push(goal);
  const extra=products(system);system=asked=[...system,...extra];
  if(infeasible(system,spend))return true;
  const pairs=new Map();
  for(const f of system)for(const m of f.t.keys())if(m.includes('*')){
   const f=factors(m);if(f.length===2)pairs.set(m,f);
   // x*x*x is x times x*x.
   else if(f.length===3)new Set(f).forEach(a=>{const i=f.indexOf(a);pairs.set(m+' '+a,[a,f.filter((_,j)=>j!==i).join('*')])});
  }
  if(!pairs.size||pairs.size>4)return false;
  // (a - la)(b - lb) >= 0 and its three companions, from constant bounds.
  const found=new Map(),bound=m=>{
   if(!found.has(m))found.set(m,[edge(system,m,1),edge(system,m,-1)]);
   return found.get(m);
  };
  const more=[];
  for(const [a,b] of pairs.values()){
   const x=atom(a),y=atom(b),[la,ha]=bound(a),[lb,hb]=bound(b);
   // A number that can only be c: then the product is c times the other, whatever that is.
   for(const [l,h,p,q] of [[la,ha,x,y],[lb,hb,y,x]])if(l!==null&&l===h){const d=times(shift(p,-l),q);more.push(d,scale(d,-1n))}
   for(const [u,v,s] of [[la,lb,1n],[ha,hb,1n],[la,hb,-1n],[ha,lb,-1n]])
    if(u!==null&&v!==null)more.push(scale(times(shift(x,-u),shift(y,-v)),s));
  }
  // The goal itself times a quantity of known sign, if that speaks of the same products.
  if(goal.t.size<=3&&[...goal.t.keys()].every(m=>!m.includes('*'))){
   const met=new Set(system.flatMap(f=>[...f.t.keys()]));
   for(const [m,[l,h]] of [...found])for(const [k,s] of [[l,1n],[h,-1n]])if(k!==null){
    const p=times(goal,scale(shift(atom(m),-k),s));
    if(p&&[...p.t.keys()].every(m=>met.has(m)))more.push(p);
   }
  }
  return more.length>0&&infeasible([...system,...more],spend);
 }
 // p >= 0 holds when p <= -1 contradicts the facts of this path.
 function prove(path,p){
  if(isConst(p))return p.c>=0n;
  spend(1);
  if(refuted(path,p))return false;
  // Often the claim is a known fact with a different constant.
  for(const f of path.facts)if(f.c<=p.c&&f.t.size===p.t.size){
   let same=true;for(const [m,a] of f.t)if(p.t.get(m)!==a){same=false;break}
   if(same)return true;
  }
  // The same expression often returns with another constant. What was proved
  // stays proved as facts arrive. What failed is only final for these facts.
  if(!path.memo||path.at!==path.facts.length){
   path.memo=new Map([...path.memo||[]].filter(([,m])=>m.yes!==null).map(([k,m])=>[k,{yes:m.yes,no:null}]));
   path.at=path.facts.length;
  }
  const key=terms(p);let m=path.memo.get(key);
  if(!m)path.memo.set(key,m={yes:null,no:null});
  if(m.yes!==null&&p.c>=m.yes)return true;
  if(m.no!==null&&p.c<=m.no)return false;
  const ok=impossible(path.facts,shift(scale(p,-1n),-1n));
  if(ok)m.yes=p.c;else{m.no=p.c;if(witness)remember(path,asked)}
  return ok;
 }
 // The same division gives the same number. Then an element that is found by one is known again.
 const divided=new Map(),share=(op,x,y)=>{if(!sorts.length)return fresh();const key=op+terms(x)+' '+x.c+'|'+terms(y)+' '+y.c;if(!divided.has(key))divided.set(key,worked(op,x,y,fresh()));return divided.get(key)};
 function quotient(path,x,y,remainder){
  if(isConst(y)&&y.c<0n||!isConst(y)&&!prove(path,shift(y,-1n))&&prove(path,shift(scale(y,-1n),-1n))){
   const [q,r]=quotient(path,x,scale(y,-1n),remainder);return [scale(q,-1n),r];
  }
  const positive=isConst(y)?y.c>0n:prove(path,shift(y,-1n));
  const up=prove(path,x),down=!up&&prove(path,scale(x,-1n)),q=share('/',x,y);
  if(!positive){
   // Nonzero divisor of unknown sign: magnitudes still cannot grow.
   const r=share('%',x,y);
   if(up){know(path,add(x,q));know(path,sub(x,q));know(path,r);know(path,sub(x,r))}
   if(down){know(path,sub(q,x));know(path,scale(add(q,x),-1n));know(path,scale(r,-1n));know(path,sub(r,x))}
   return [q,r];
  }
  const product=times(q,y);
  if(!product){return [q,share('%',x,y)]}
  const r=sub(x,product),top=shift(y,-1n);
  if(!down)know(path,sub(top,r));
  if(!up)know(path,add(top,r));
  const two=isConst(y)?y.c>=2n:prove(path,shift(y,-2n));
  if(up){know(path,r);know(path,q);know(path,sub(x,scale(q,two?2n:1n)));if(pace&&prove(path,sub(x,y))){know(path,shift(q,-1n));know(path,sub(sub(x,r),y))}}
  if(down){know(path,scale(r,-1n));know(path,scale(q,-1n));know(path,sub(scale(q,two?2n:1n),x))}
  // x < b * y means x / y < b: so after x*x > n, the number n / x is below x.
  if(up&&!isConst(y)&&path.vars)for(const b of new Set([...path.vars].filter(([n,v])=>v.poly&&n[0]!=='$'&&!isConst(v.poly)).slice(0,8).map(([,v])=>v.poly))){const p=times(b,y);if(p&&[...p.t.keys()].every(m=>path.facts.some(f=>f.t.has(m)))&&prove(path,shift(sub(p,x),-1n)))know(path,shift(sub(b,q),-1n))}
  return [q,r];
 }
 function mark(kind,key,ok,log){const m=log[kind];m.set(key,(m.get(key)??true)&&ok)}
 // Every contract check that fails refuses the program, so a declared range
 // may be assumed wherever execution continues past it.
 function fits(path,p,v,key,log){
  const d=decl(p);if(d.t!=='int')return;
  if(v){
   let ok=(d.lo===null||prove(path,shift(v,-d.lo)))&&(d.hi===null||prove(path,shift(scale(v,-1n),d.hi)));
   if(ok&&p.nonzero)ok=prove(path,shift(v,-1n))||prove(path,shift(scale(v,-1n),-1n));
   mark('fits',key,ok,log);describe(path,v,d);
  }else mark('fits',key,d.lo===null&&d.hi===null&&!p.nonzero,log);
 }
 /* The tightest limits that can be proved for each value that is stored, for smart.js.
    They are measured in the last round of a loop, when its claims are settled. */
 /* For cost.js: how fast does each loop get to its end? Every loop has a counter of its
    trips, of all of them since the function began. pace maps a loop to what is proved. */
 const pace=fn.pace||null,entered=new Set(),serials=new Map();let depth=0;
 // Every call of the function to itself, and what each of them was given on this path: 0 where it was not made.
 const mine=[],given_=(i,p)=>'$trips!'+i+'_'+p.name;let circled=false;
 if(pace)(function look(x){if(!x||typeof x!=='object')return;if(x.k==='call'&&x.name===fn.name&&!mine.includes(x))mine.push(x);for(const y of Object.values(x))look(y)})(body);
 if(pace)(function visit(b){for(const s of b){if(['while','for','forever'].includes(s.k))serials.set(s,'$trips#'+serials.size);for(const x of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(x)visit(x)}})(body);
 const within=(b,out=[])=>{for(const s of b){if(serials.has(s))out.push(s);for(const x of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(x)within(x,out)}return out};
 // Quantities that the tests of a loop keep positive, as functions of a state, or null where they mean nothing.
 const gauges=new Map(),flat=x=>JSON.stringify(x,(k,v)=>typeof v==='bigint'?String(v):v);
 // A loop can be met on several paths. Only what holds on all of them counts.
 function blend(map,s,x){
  const old=map.get(s);if(!old){map.set(s,x);return}
  const both=(a,b)=>{const met=new Set(b.map(flat));return a.filter(y=>met.has(flat(y)))};
  const paid=new Map();for(const [y,list] of old.paid){const l=both(list,x.paid.get(y)||[]);if(l.length)paid.set(y,l)}
  map.set(s,{falls:both(old.falls,x.falls),facts:both(old.facts,x.facts),whole:both(old.whole,x.whole),rises:both(old.rises,x.rises),climbs:both(old.climbs,x.climbs),paid,none:old.none&&x.none,idle:old.idle&&x.idle,few:old.few!==null&&x.few!==null?Math.max(old.few,x.few):null,plus:old.plus&&x.plus,peeled:old.peeled||x.peeled,gauges:old.gauges.filter(g=>x.gauges.includes(g))});
 }
 const apart=e=>e.k==='logic'?apart(e.a)||apart(e.b):e.k==='binary'&&e.op==='!='&&![e.a,e.b].some(x=>x.k==='binary'&&'/%'.includes(x.op));
 function gauge(s){
  if(gauges.has(s))return gauges.get(s);
  const out=[],at=(e,p)=>{let ok=true;(function look(x){if(x.k==='name'&&!p.vars.get(x.name)?.poly)ok=false;if(x.a)look(x.a);if(x.b)look(x.b)})(e);return ok?value(e,fork(p),blank()):null};
  const put=(a,b)=>{const g=p=>{const x=at(a,p),y=at(b,p);return x&&y?sub(x,y):null};g.twice=p=>{const x=at(a,p),y=at(b,p);return x&&y?sub(scale(x,2n),y):null};out.push(g)};
  const tests=(e,leave)=>{
   e=Known.flat(e)||e;
   if(e.k==='logic'){tests(e.a,leave);tests(e.b,leave);return}
   const still=e=>unary(e)||e.k==='index'&&unary(e.index)&&!alters(s.body).has(e.name);   // an element that this loop leaves alone
   if(e.k!=='binary'||!still(e.a)||!still(e.b))return;
   const op=leave?inverse[e.op]:e.op;
   if(op[0]==='<'||op==='!=')put(e.b,e.a);
   if(op[0]==='>'||op==='!=')put(e.a,e.b);
  };
  if(s.e&&s.k==='while')tests(s.e,false);
  (function exits(b){for(const x of b)if(x.k==='if'){if(out.length<10&&(leaves(x.yes)||leaves(x.no)))tests(x.e,leaves(x.yes));exits(x.yes);exits(x.no)}})(s.body);
  const list=out.slice(0,10),n=list.length;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)list.push(p=>{const x=list[i](p),y=list[j](p);return x&&y?add(x,y):null});
  // A stack gets shorter, or it gets longer and a mark is gone: a search pops one and appends at most those that it marks.
  const first_=list[0];if(s.k==='while'&&s.e&&n)for(const t of tallies)if(t.stack&&alters(s.body).has(t.name)&&t.stack.some(m=>writes(s.body).has(m))){const g=p=>{const x=first_(p),y=p.open?.get(t);return x&&y?add(x,y):null};g.count=true;list.unshift(g)}
  gauges.set(s,list);return list;
 }
 const spot=s=>s.of||s.name+'@'+s.line,spans=fn.spans||null;let measuring=!!spans;
 // The limits of v that the facts give, with one elimination in place of a search. null if that says nothing.
 function limits_(path,v){
  const key=terms(v)+' '+v.c;if(path.spread?.at===path.facts.length&&path.spread.key===key)return path.spread.is;
  const z=atom('z'),system=related(path.facts,v);system.push(sub(z,v),sub(v,z));left=null;
  let bad;try{bad=quick([...system,...products(system)],spend,number('z'))}catch(e){if(e!==LARGE)throw e;left=null}
  path.spread={at:path.facts.length,key,is:bad?null:left};return path.spread.is;
 }
 function limit(path,v,side){   // the least k with side*v <= k
  const x=scale(v,-side),holds=k=>prove(path,shift(x,k));
  if(isConst(v))return side*v.c;
  const at=limits_(path,v),end=at&&(side>0n?at.hi:at.lo===null?null:-at.lo);
  if(at&&end!==null&&holds(end)&&!holds(end-1n))return end;
  let good=null,step=1n,k=0n;const far=1n<<130n;
  if(!holds(far))return null;if(holds(-far))return;   // most often there is no limit, or no run
  if(holds(0n)){good=0n;while(step<=1n<<130n&&holds(-step)){good=-step;step*=2n}if(step>1n<<130n)return}   // no run comes here
  else{while(step<=1n<<130n&&!holds(step))step*=2n;if(step>1n<<130n)return null;good=step}
  let bad=good<=0n?-step:step===1n?0n:step/2n;
  while(good-bad>1n){k=floorDiv(good+bad,2n);if(holds(k))good=k;else bad=k}
  return good;
 }
 // Ranges have an effort of their own, so that a proof does not fail because somebody asks for them.
 let asked_=0;
 function span(key,path,v){
  if(!measuring||!key)return;
  if(asked_>most){spans.set(key,[null,null]);return}
  const kept=work;work=0;
  try{reached(key,path,v)}catch(e){if(!(e instanceof GiveUp))throw e;spans.set(key,[null,null])}finally{asked_+=work;work=kept}
 }
 function reached(key,path,v){
  // What is known from other paths often covers this one, and that takes a single proof.
  const old=spans.get(key),within=side=>{if(!old)return false;const k=old[side<0n?0:1];return k===null||!!v&&prove(path,shift(scale(v,-side),side*k))};
  const hi=v?within(1n)?old[1]:limit(path,v,1n):null;if(v&&hi===undefined)return;
  const low=v?within(-1n)?old[0]===null?null:-old[0]:limit(path,v,-1n):null,lo=low==null?null:-low;if(v&&low===undefined)return;
  spans.set(key,old?[old[0]===null||lo===null?null:old[0]<lo?old[0]:lo,old[1]===null||hi===null?null:old[1]>hi?old[1]:hi]:[lo,hi]);
 }
 // Walk the left spine explicitly so flat arithmetic stays in source order
 // without consuming several host frames per operand. Keep ?? lazy.
 function value(e,path,log){
  if(e.k==='binary'&&e.a.k==='binary'&&!comparisons.has(e.op)&&e.op!=='??'){
   const stack=[];
   while(e.k==='binary'&&!comparisons.has(e.op)&&e.op!=='??'){stack.push(e);e=e.a}
   let v=value(e,path,log);
   while(stack.length){
    const x=stack.pop();
    v=observe(x,path,log,worth(x,path,log,v));
   }
   return v;
  }
  return observe(e,path,log,worth(e,path,log));
 }
 function observe(e,path,log,v){
  // A number that wraps: does it stay in its type here?
  if(e.within)mark('fits',e,!!v&&!Array.isArray(v)&&prove(path,shift(v,-e.within.lo))&&prove(path,shift(scale(v,-1n),e.within.hi)),log);
  return v;
 }
 // What a function gets for an argument that is an array.
 const lent=(a,path)=>{if(!a)return {};const x=path.vars.get(a.name);return a.k==='part'&&x?{...x,len:path.vars.get(a.top)?.poly,input:false}:x};
 function worth(e,path,log,left){
  const val=x=>value(x,path,log);
  switch(e.k){
   case 'num':return constant(e.v);
   case 'name':{const v=path.vars.get(e.name);return v?.poly??null}
   case 'prop':mark('never',e,false,log);val(e.a);return fresh();
   case 'any':return fresh();
   case 'part':return null;
   case 'index':{
    const a=path.vars.get(e.name),i=val(e.index);
    if(!a?.len)throw new GiveUp();
    // Of a list, only the elements below its length exist. The length never passes the array.
    const end=e.top?path.vars.get(e.top)?.poly:a.len;
    mark('safe',e,!!i&&!!end&&prove(path,i)&&prove(path,shift(sub(end,i),-1n)),log);
    // An input that nobody changes: equal positions hold equal values.
    if(i&&isConst(i)&&spots_.get(e.name)?.includes(i.c)&&path.vars.get(spot_of(e.name,i.c))?.poly)return path.vars.get(spot_of(e.name,i.c)).poly;
    if(watched.has(e.name)&&i){
     const key=e.name+' '+i.c+' '+terms(i),known=sorted.has(e.name)?look(path,e.name,i):path.reads?.get(key);if(known)return sorted.has(e.name)?met(path,e.name,i,known):known;
     const v=fresh(),low=least_.get(e.name);(path.reads??=new Map()).set(key,v);
     if(a.cells)describe(path,v,{lo:a.cells[0],hi:a.cells[1]});if(low!==undefined)know(path,shift(v,-low));if(sorted.has(e.name)){spelled.set(key,i);return met(path,e.name,i,v)}return element(path,v,e.name,i);
    }
    const v=element(path,a.input&&i?read(e.name,i):fresh(),e.name,i);
    if(a.text)describe(path,v,{lo:0n,hi:255n});else if(a.cells)describe(path,v,{lo:a.cells[0],hi:a.cells[1]});
    return v;
   }
   case 'binary':{
    if(comparisons.has(e.op)||e.op==='??')throw new GiveUp();
    const a=(left===undefined?val(e.a):left)??fresh(),b=val(e.b)??fresh();
    if(e.op==='+')return add(a,b);
    if(e.op==='-')return sub(a,b);
    if(e.op==='*')return times(a,b)??fresh();
    const zero=isConst(b)?b.c===0n:!prove(path,shift(b,-1n))&&!prove(path,shift(scale(b,-1n),-1n));
    mark('safe',e,!zero,log);
    if(zero)return fresh();
    // Within one turn, a remainder is a difference. numbers.js says which turn is likely.
    if(e.turn!==undefined&&isConst(b)&&prove(path,shift(a,-e.turn))&&prove(path,shift(scale(a,-1n),e.turn+b.c-1n)))return shift(a,-e.turn);
    return quotient(path,a,b)[e.op==='/'?0:1];
   }
   case 'call':{
    if(e.name==='error')return fresh();
    if(e.name==='len'){const a=path.vars.get(e.args[0].name);if(!a?.len)throw new GiveUp();return a.len}
    if(e.name==='finite_int')return fresh();
    const xs=e.args.map(val);
    if(e.name==='min'||e.name==='max'){
     let [a,b]=xs.map(x=>x??fresh());if(e.name==='min'){a=scale(a,-1n);b=scale(b,-1n)}
     let m;
     if(prove(path,sub(a,b)))m=a;else if(prove(path,sub(b,a)))m=b;
     else{
      m=fresh();know(path,sub(m,a));know(path,sub(m,b));
      if(prove(path,scale(a,-1n))&&prove(path,scale(b,-1n)))know(path,scale(m,-1n));
     }
     return e.name==='min'?scale(m,-1n):m;
    }
    if(e.name==='bits'||e.name==='sbits')return describe(path,fresh(),{lo:1n});
    // How many elements are not marked when the function calls itself? No fewer are marked when the call returns.
    const own_=marked.length&&e.name===fn.name?{open:new Map(marked.map(w=>{const a=e.args[fn.params.findIndex(p=>p.name===w.name)],t=a?.k==='name'&&tallies.find(t=>t.name===a.name&&t.op===w.op&&t.c===w.c);return [w,t&&path.open?.get(t)&&{t,n:path.open.get(t),name:a.name}]})),reads:new Map(path.reads||[])}:null;
    if(marked.length&&!own_)for(const i of e.changes||[])for(const t of marked)if(t.name===e.args[i]?.name)mark('lifts',t,false,log);
    if(e.changes&&pacts_(e).length){path.was=new Map(path.open||[]);path.held=new Map(path.reads||[]);path.before=new Map([...taken.map(n=>[n,cell_(path,n)]),...spots.map(n=>[n,path.vars.get(n)?.poly])])}
    if(sorts.length)for(const i of e.changes||[])if(e.args[i]?.name)renew(path,e.args[i].name);
    for(const i of e.changes||[])if(watched.has(e.args[i]?.name)){forget(path,e.args[i].name);if(least_.has(e.args[i].name))mark('cells',e.args[i].name,false,log)}
    const hold=held_(e,xs,path,log);
    const f=output(e.name),v=fresh(),given=()=>e.args.map((a,i)=>xs[i]?{poly:xs[i]}:lent(a,path)||{});
    // Do these arguments meet every condition of one of the lists?
    const among=(lists,params)=>{
     if(!lists?.length)return false;
     const q={vars:new Map(),facts:path.facts.slice()};given().forEach((x,i)=>q.vars.set(params[i].name,x));
     return lists.some(list=>list.every(c=>claim(c,q)));
    };
    if(e.name===fn.name&&!path.dead){
     const at=mine.indexOf(e);if(depth)circled=true;
     log.sites.push({e,line:e.line,facts:path.facts.slice(),args:given(),...own_?{open:new Map([...own_.open].flatMap(([w,x])=>x?[[w,x.n]]:[])),reads:own_.reads,names:new Map([...own_.open].flatMap(([w,x])=>x?[[w,x.name]]:[]))}:{},...at<0?{}:{at,vars:new Map(path.vars)}});
     if(own_)for(const [w,x] of own_.open){if(x&&!fn.unwaned?.includes(waning(w)))know(path,sub(x.n,path.open.get(x.t)));else mark('lifts',w,false,log)}
     if(at>=0)fn.params.forEach((p,i)=>{if(xs[i])path.vars.set(given_(at,p),{poly:xs[i]})});
     // Suppose that no input of this case returns. A run that must first finish a call from the same case then never does.
     // Only the question "does it never halt?" may suppose this.
     if(fn.probe?.suppose&&among([cases],fn.params))path.dead=true;
    }else if(f?.service&&fn.probe){
     const never=f.claim==='nohalt'||among(f.zones?.never,f.params);
     mark('calls',e,!never&&among(f.zones?.halts,f.params),log);
     if(never)path.dead=true;
    }
    if(f?.output){
     f.params.forEach((p,i)=>fits(path,p,xs[i],e.args[i],log));
     if(f.requires.length){
      const q={vars:new Map(),facts:path.facts.slice()};
      f.params.forEach((p,i)=>q.vars.set(p.name,xs[i]?{poly:xs[i]}:lent(e.args[i],path)));
      mark('fits',e,f.requires.every(s=>claim(s.e,q)),log);
     }
     const results=f.fields?f.fields.map((x,i)=>['result.'+x.name,describe(path,fresh(),f.outputs[i])]):
      f.type==='int'?[['result',describe(path,v,f.output)]]:[];
     // The helper has already passed its own ensure clauses.
     const known=new Map(results.map(([n,poly])=>[n,{poly}]));
     f.params.forEach((p,i)=>known.set(p.name,xs[i]?{poly:xs[i]}:p.out||!e.args[i]?{}:{len:lent(e.args[i],path)?.len}));
     for(const a of f.assertions||[])if(!a.sum)learn(a.e,{vars:known,facts:path.facts});
     if(f.fields)return results.map(r=>r[1]);
    }
    hold?.(v);
    return v;
   }
   default:throw new GiveUp();
  }
 }
 // How much room is asked for, given the arguments, and how many are not marked.
 /* k^n, and the number of digits of n in base k, are unknowns of their own: one for each n that is met.
    A negative n counts as 0, and 0 has no digits. What is known about them is linear:
      k^n >= (k - 1) n + 1     k^n >= k^d * k^m if m + d <= n     and for 0 <= n <= h, h * k^n <= h + (k^h - 1) n
      h * digits(n) >= n for n <= h     digits(n) >= digits(m) + 1 if k * m <= n and n >= 1
    Growth.lean has the proofs. */
 const grown=new Map(),power_=(k,n)=>k**(n>0n?n:0n),digits_=(k,n)=>{let d=0n;for(;n>0n;n/=k)d++;return d};
 function grows(p,j,v){
  const k=j.grow||j.parts;if(!v)return null;
  if(isConst(v))return v.c>4096n&&j.grow?null:constant(j.grow?power_(k,v.c):digits_(k,v.c));
  const what=(j.grow?'^':'#')+k,key=what+' '+v.c+' '+terms(v);if(!grown.has(key))grown.set(key,{what,v,x:fresh()});
  const {x}=grown.get(key),h=limit(p,v,1n)??null,plain_=prove(p,v);
  if(j.grow){
   know(p,shift(x,-1n));know(p,shift(sub(x,scale(v,k-1n)),-1n));
   if(h!==null&&h<=4096n){know(p,shift(scale(x,-1n),power_(k,h)));if(h>0n&&plain_)know(p,shift(sub(scale(v,power_(k,h)-1n),scale(x,h)),h))}
  }else{
   know(p,x);if(h!==null){know(p,shift(scale(x,-1n),digits_(k,h)));if(h>0n)know(p,sub(scale(x,h),v))}
  }
  let few=0;for(const g of grown.values())if(g.what===what&&g.x!==x&&few++<4){
   const by=sub(g.v,v);
   if(j.grow){if(plain_)for(let d=3n;d>=0n;d--)if(prove(p,shift(by,-d))){know(p,sub(g.x,scale(x,k**d)));break}}
   else if(plain_&&prove(p,shift(g.v,-1n))&&prove(p,sub(g.v,scale(v,k))))know(p,shift(sub(g.x,x),-1n));
   else if(prove(p,by))know(p,sub(g.x,x));
  }
  return x;
 }
 // How often the whole room is counted: with k calls, k - 1 times the room is a whole number.
 const over_=j=>j.kind.over||1n;
 const until_=(k,int)=>{const v=int(k.by);if(!k.upto||!v)return v;const l=k.upto.by===undefined?constant(0n):int(k.upto.by);return l&&shift(sub(l,v),k.upto.c)};
 const asks_=(k,int,len,open,p)=>k.grow||k.parts?(x=>x&&shift(scale(x,k.times),k.plus))(grows(p,k,until_(k,int))):k.less!==undefined?int(k.by)&&int(k.less)&&shift(sub(int(k.by),int(k.less)),k.plus):k.times!==undefined?(x=>x&&shift(scale(x,k.times),k.plus))(until_(k,int)):k.at!==undefined?open(k):k.of!==undefined?len(k.of)&&int(k.by)&&sub(len(k.of),int(k.by)):k.by!==undefined?int(k.by):k.n!==undefined?constant(k.n):null;
 const place_=(name,i)=>name+' '+i.c+' '+terms(i),cell_=(p,name)=>p.reads?.get(name+' 0 ');
 /* A call to a function that asks for room. Its callers prove that there is, and then they know
    how long the lists are when it returns. */
 function held_(e,xs,path,log){
  const list=pacts_(e);if(!list.length)return null;
  const tally=k=>{const a=e.args[k.at];return a.k==='name'&&tallies.find(t=>!t.sum&&t.name===a.name&&t.op===k.op&&t.c===k.c)};
  // Not one element is marked, or this one was looked at.
  const clear_=(t,i)=>{const n=path.was.get(t),v=i&&path.held.get(place_(t.name,i));return !!n&&prove(path,shift(n,-t.size))||!!v&&passes(path,t,v)===true};
  const were=list.map(j=>{
   const L=j.how==='from'?xs[j.from]:j.how==='cell'?(x=>x&&scale(x,j.sign))(path.before?.get(spot_of(e.args[j.from].name,j.place))):path.before?.get(e.args[j.from].name),x=asks_(j.kind,i=>xs[i],i=>lent(e.args[i],path)?.len,k=>path.was?.get(tally(k)),path),ok=!j.pre||!!L&&!!x&&prove(path,sub(scale(shift(scale(L,-1n),j.cap),over_(j)),x))&&(j.kind.here===undefined||clear_(tally(j.kind),xs[j.kind.here]));
   if(e.name===fn.name)mark('pacts','pre '+j.list,ok,log);else mark('room',e,ok,log);
   if(e.name===fn.name)j.last=x&&(p=>(p===path||[...x.t.keys()].every(m=>p.facts.some(f=>f.t.has(m)))?x:asks_(j.kind,i=>xs[i],()=>null,()=>null,p)||x));
   return {j,L,x};
  });
  return v=>{for(const {j,L,x} of were){
   let R=v;if(j.how==='new'){R=describe(path,fresh(),{lo:0n,hi:j.cap});path.reads.set(e.args[j.from].name+' 0 ',R)}
   if(j.how==='cell')R=counter(path,e.args[j.from].name,j);if(!R)continue;
   if(!L)continue;
   if(j.low)know(path,sub(L,R));if(j.high)know(path,sub(R,L));
   // A number below 0 asks for nothing, and gets nothing.
   if(j.top&&x&&j.kind.at===undefined&&!prove(path,x)){if(prove(path,scale(x,-1n)))know(path,sub(L,R));continue}
   if(j.top&&x){const t=j.kind.at!==undefined&&tally(j.kind);know(path,add(scale(sub(L,R),over_(j)),t?sub(x,path.open.get(t)):x))}
  }};
 }
 // The same promises, where this function returns.
 function kept_pacts(p,v,log){for(const j of pacts){
  const R=j.how==='from'?v:j.how==='cell'?counter(p,j.of,j):cell_(p,fn.params[j.from].name),{L,x}=j,say=(k,f)=>{if(j[k])mark('pacts',k+' '+j.list,!!R&&!!L&&prove(p,f()),log)};
  say('low',()=>sub(L,R));say('high',()=>sub(R,L));
  if(j.top){const t=j.kind.at!==undefined&&tallies.find(t=>!t.sum&&t.name===fn.params[j.kind.at].name&&t.op===j.kind.op&&t.c===j.kind.c),n=t&&p.open?.get(t);if(!x||t&&!n)mark('pacts','top '+j.list,false,log);else if(!t&&R&&prove(p,sub(L,R)))say('top',()=>constant(0n));else say('top',()=>add(scale(sub(L,R),over_(j)),t?sub(x,n):x))}
 }}
 // Is a comparison true on this path, whatever the unknowns are?
 function claim(e,q){
  if(e.k==='logic')return e.op==='and'?claim(e.a,q)&&claim(e.b,q):claim(e.a,q)||claim(e.b,q);
  if(e.k!=='binary'||!comparisons.has(e.op)||!unary(e.a)||!unary(e.b))return false;
  const l=value(e.a,q,blank()),r=value(e.b,q,blank());if(!l||!r)return false;
  const d=sub(r,l),no=scale(d,-1n);
  switch(e.op){
   case '<':return prove(q,shift(d,-1n));
   case '<=':return prove(q,d);
   case '>':return prove(q,shift(no,-1n));
   case '>=':return prove(q,no);
   case '==':return prove(q,d)&&prove(q,no);
   default:return prove(q,shift(d,-1n))||prove(q,shift(no,-1n));
  }
 }
 // Record a comparison that is already known to hold.
 function learn(e,q){
  if(e.k!=='binary'||!comparisons.has(e.op)||!unary(e.a)||!unary(e.b))return;
  const l=value(e.a,q,blank()),r=value(e.b,q,blank());if(!l||!r)return;
  const d=sub(r,l),no=scale(d,-1n);
  if(e.op==='<')know(q,shift(d,-1n));
  if(e.op==='<='||e.op==='==')know(q,d);
  if(e.op==='>')know(q,shift(no,-1n));
  if(e.op==='>='||e.op==='==')know(q,no);
 }
 const feasible=path=>{
  if(examples(path).length)return true;
  const system=[...path.facts,...products(path.facts)];
  if(infeasible(system,spend))return false;
  if(witness)remember(path,system);return true;
 };
 const assume=(e,path,yes,log)=>{const f=Known.flat(e),ps=live(suppose(e,path,yes,log));return f?ps.flatMap(p=>assume(f,p,yes,blank())):ps};
 function suppose(e,path,yes,log){
  if(e.k==='logic'){
   const [a,b]=[e.a,e.b];
   const both=(e.op==='and')===yes;
   if(both)return assume(a,path,yes,log).flatMap(p=>assume(b,p,yes,log));
   return [...assume(a,fork(path),yes,log),...assume(a,path,!yes,log).flatMap(p=>assume(b,p,yes,log))];
  }
  if(e.k!=='binary'||!comparisons.has(e.op))throw new GiveUp();
  const l=value(e.a,path,log)??fresh(),r=value(e.b,path,log)??fresh(),op=yes?e.op:inverse[e.op],d=sub(r,l);
  // A test of a product: the signs of its factors may already decide it.
  const own=e=>e.k==='binary'&&(e.op==='*'||'+-'.includes(e.op)&&(own(e.a)||own(e.b))),signed=!own(e.a)&&!own(e.b)?()=>false:x=>[...x.t.keys()].some(m=>m.includes('*'))&&impossible(path.facts,x);
  const with_=(p,...ps)=>{if(ps.some(signed))return [];ps.forEach(x=>know(p,x));return feasible(p)?[p]:[]};
  const less=shift(d,-1n),more=shift(scale(d,-1n),-1n);
  if(watched.size)for(const [x,v] of [[e.a,l],[e.b,r]])if(x.k==='index'&&watched.has(x.name))return some(compared(),x.name,v);
  return compared();
  function compared(){switch(op){
   case '<':return with_(path,less);
   case '<=':return with_(path,d);
   case '>':return with_(path,more);
   case '>=':return with_(path,scale(d,-1n));
   case '==':return with_(path,d,scale(d,-1n));
   default:return [...with_(fork(path),less),...with_(path,more)];
  }}
 }
 // An element that passes a test is one of those that pass, and one that fails is not.
 const some=(ps,name,v)=>{for(const p of ps)for(const t of tallies)if(!t.sum&&t.name===name&&p.open?.has(t)){const n=p.open.get(t),is=passes(p,t,v);if(is!==null)know(p,is?shift(n,-1n):shift(sub(constant(t.size),n),-1n))}return ps};
 // Only the halting machine compares variables with the number of trips itself.
 const scalars=path=>[...path.vars].filter(([n,v])=>v.poly&&(fn.probe||!n.startsWith('$trips'))).map(([n])=>n);
 /* A variable that nothing mentions from here on needs no guesses. near holds the names that
    the statement at hand or a later one mentions. Fewer guesses, and each still gets a proof. */
 const spoken=new WeakMap(),paths_=new WeakMap();
 const mentions=s=>{let out=spoken.get(s);if(!out){out=new Set();(function walk(x){for(const v of Object.values(x))if(typeof v==='string')out.add(v);else if(v&&typeof v==='object')walk(v)})(s);spoken.set(s,out)}return out};
 let near=new Set([...fn.params.map(p=>p.name),...[...fn.requires||[],...fn.assertions||[]].flatMap(s=>[...mentions(s)])]);
 const written=mentions(body),stale=n=>written.has(n)&&!near.has(n);
 function ahead(stmts){
  const old=paths_.get(stmts);if(old?.near===near)return old.sets;
  const sets=[];let last=near;
  for(let i=stmts.length-1;i>=0;i--){const own=mentions(stmts[i]);if([...own].some(n=>!last.has(n)))last=new Set([...last,...own]);sets[i]=last}
  paths_.set(stmts,{near,sets});return sets;
 }
 // Claims have the form f(variables) >= 0, so the same claim can be tested at
 // the start of a loop, at its head and after its body.
 function claims(names,path,ks,entry){
  const at=n=>p=>p.vars.get(n).poly,out=[];
  names=names.filter(n=>!stale(n));
  const others=[...scalars(path).filter(n=>!stale(n)).map(at),...[...path.vars].filter(([n,v])=>v.len&&!isConst(v.len)&&!stale(n)).map(([n])=>p=>p.vars.get(n).len)];
  const put=(a,b)=>out.push(p=>sub(a(p),b(p)));
  for(const n of names){
   const x=at(n);
   if(entry){const e=path.vars.get(n).poly;put(x,()=>e);put(()=>e,x)}
   for(const y of others){put(x,y);put(y,x)}
   for(const y of others){put(x,p=>shift(y(p),-1n));put(p=>shift(y(p),1n),x)}
   for(const k of ks){const c=constant(k);put(x,()=>c);put(()=>c,x)}
  }
  return out;
 }
 // A list that two counters fill together, as in a merge: its length is the sum of both.
 function together(moved,lists=moved){
  const at=n=>p=>p.vars.get(n).poly,others=moved.filter(m=>m[0]!=='$').slice(0,4);
  return lists.filter(n=>n.startsWith('$len_')).flatMap(n=>others.flatMap((a,i)=>others.slice(i+1).map(b=>p=>sub(at(n)(p),add(at(a)(p),at(b)(p))))));
 }
 // Forget which path was taken. Keep shared facts and any claim true on all.
 let shared=[];   // what an outer loop that is followed trip by trip wants to know after every join
 function join(paths,ks){
  if(paths.length<2)return paths;
  const [first,...rest]=paths,differ=[],same=same_poly;
  const all=rest.map(p=>new Set(p.facts)),out={vars:new Map(first.vars),facts:first.facts.filter(f=>all.every(s=>s.has(f)))};
  if(tallies.length&&first.open){
   out.open=new Map();out.reads=new Map([...first.reads||[]].filter(([k,v])=>rest.every(p=>p.reads?.has(k)&&same(p.reads.get(k),v))));
   for(const [t,x] of first.open)if(rest.every(p=>p.open?.has(t)))out.open.set(t,rest.every(p=>same(p.open.get(t),x))?x:fresh());
  }
  if(sorts.length){
   out.owed=(first.owed||[]).filter(f=>rest.every(p=>p.owed?.some(g=>same_fact(f,g)&&ends_.every(k=>same(f[k],g[k])))));
   out.whole=new Map([...first.whole||[]].filter(([n,v])=>rest.every(p=>p.whole?.has(n)&&same(p.whole.get(n),v))));out.ver=new Map(first.ver);
   for(const n of new Set(paths.flatMap(p=>[...p.ver?.keys()||[]])))if(rest.some(p=>version(p,n)!==version(first,n)))out.ver.set(n,++versions);
  }
  for(const [n,v] of first.vars)if(v.poly&&!rest.every(p=>same(p.vars.get(n).poly,v.poly))){differ.push(n);out.vars.set(n,{...v,poly:fresh()})}
  // What was an example for one of the paths is one for the result.
  const numbers=(p,e)=>{const v=new Map(e.v);for(const n of differ){const q=p.vars.get(n).poly;for(const m of q.t.keys())for(const f of factors(m))if(!v.has(f))v.set(f,0n);v.set([...out.vars.get(n).poly.t.keys()][0],weigh(v,q))}return {v,n:out.facts.length,mine:true}};
  out.models=paths.slice(0,6).flatMap(p=>examples(p).slice(0,paths.length>3?1:2).map(e=>numbers(p,e))).slice(0,6);
  if(out.open)for(const [t,x] of out.open){
   if(same(x,first.open.get(t))&&!t.mates.some(n=>differ.includes(n)))continue;
   if(!same(x,first.open.get(t))){count_(out,t,x);if(t.given){const most=paths.map(p=>p.open.get(t)).find(m=>paths.every(p=>prove(p,sub(m,p.open.get(t)))));if(most)know(out,sub(most,x))}}
   for(const n of t.mates)if(out.vars.get(n)?.poly)for(const sign of [1n,-1n]){
    const all=p=>t.sum?sub(p.vars.get(n).poly,p.open.get(t)):add(p.vars.get(n).poly,p.open.get(t)),most=paths.map(all).find(m=>paths.every(p=>prove(p,scale(sub(m,all(p)),sign))));
    if(most)know(out,scale(sub(most,all(out)),sign));
   }
  }
  if(!differ.length)return [out];
  // A loop inside made no more trips than its element says.
  if(pace&&out.open)for(const [t,x] of out.open)if(t.here&&same(x,first.open.get(t)))for(const n of differ)if(n.startsWith('$trips#'))for(const q of paths.slice(0,4)){
   const from=q.vars.get(n).poly;if(paths.every(p=>prove(p,sub(add(from,x),p.vars.get(n).poly)))){know(out,sub(add(from,x),out.vars.get(n).poly));break}
  }
  const constants=new Set(ks);
  for(const p of paths)for(const n of differ){const v=p.vars.get(n).poly;if(isConst(v))constants.add(v.c)}
  for(const c of [...shared,...together(differ,[...first.vars.keys()].filter(n=>first.vars.get(n).poly)).flatMap(f=>[f,p=>scale(f(p),-1n)]),...claims(differ,first,constants,false).slice(0,limits.candidates)])
   if(paths.every(p=>prove(p,c(p))))know(out,c(out));
  for(const n of differ){const v=out.vars.get(n);if(v.p)describe(out,v.poly,decl(v.p))}
  return [out];
 }
 // if a and b and c leaves three paths on which nothing was done. With many paths, those that only differ in
 // what is known become one, and what all of them know stays.
 function alike(paths){
  const groups=new Map(),say=p=>p.c+' '+terms(p);
  for(const p of paths){const key=[...p.vars].map(([n,v])=>v.poly?say(v.poly):'').join()+'|'+[...p.open||[]].map(([,x])=>say(x)).join()+(p.dead?'dead':'');const g=groups.get(key);if(g)g.push(p);else groups.set(key,[p])}
  return groups.size===paths.length?paths:[...groups.values()].flatMap(g=>join(g,constants));
 }
 const keep=(paths,names)=>paths.map(p=>({vars:new Map([...p.vars].filter(([n])=>names.has(n))),facts:p.facts,models:lend(p),reads:p.reads,open:p.open,...bound_(p)}));
 const fold=(from,to)=>{for(const k of Object.keys(from))if(k==='sites'||k==='arrive')to[k].push(...from[k]);else if(k==='pace')for(const [s,x] of from.pace)blend(to.pace,s,x);else for(const [key,ok] of from[k])mark(k,key,ok,to)};
 const blank=()=>({wanes:new Map(),pacts:new Map(),room:new Map(),less:new Map(),lifts:new Map(),cells:new Map(),safe:new Map(),fits:new Map(),stops:new Map(),holds:new Map(),never:new Map(),calls:new Map(),sites:[],arrive:[],pace:new Map()});
 const constants=new Set([-1n,0n,1n]);
 for(const k of literals(body))if(big(k)<=1n<<64n&&constants.size<14){constants.add(k);constants.add(k-1n)}
 // Constant steps of a variable in this body, for claims such as x = start - 2 * trips.
 function strides(body,name,out=new Set()){
  for(const s of body){
   if(s.k==='let'&&s.into&&name===spot_of(s.into.name,s.into.place)&&s.e.k==='binary'&&'+-'.includes(s.e.op)&&s.e.a.k==='index'&&s.e.a.name===s.into.name&&s.e.a.index.k==='num'&&s.e.a.index.v===s.into.place&&s.e.b.k==='num')out.add(s.e.op==='+'?s.e.b.v:-s.e.b.v);
   if(s.k==='set'&&s.name===name&&s.e.k==='binary'&&'+-'.includes(s.e.op)&&s.e.a.k==='name'&&s.e.b.k==='num')out.add(s.e.op==='+'?s.e.b.v:-s.e.b.v);
   for(const b of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(b)strides(b,name,out);
  }
  // A lowered tail call moves through a temporary: next = x - 2, then x = next.
  for(const s of body)if(s.k==='set'&&s.name===name&&s.e.k==='name'){
   const e=body.find(t=>t.k==='let'&&t.name===s.e.name)?.e;
   if(e?.k==='binary'&&'+-'.includes(e.op)&&e.a.k==='name'&&e.a.name===name&&e.b.k==='num')out.add(e.op==='+'?e.b.v:-e.b.v);
  }
  return out;
 }
 // Write a polynomial with the variables of one state, or null if it needs more.
 function render(p,state){
  const names=new Map();
  for(const [n,v] of state.vars)if(v.poly&&v.poly.c===0n&&v.poly.t.size===1){const [[m,a]]=v.poly.t;if(a===1n&&!names.has(m))names.set(m,n)}
  for(const [n,v] of state.vars)if(v.len&&v.len.t.size===1){const [[m,a]]=v.len.t;if(a===1n&&v.len.c===0n&&!names.has(m))names.set(m,'len('+n+')')}
  // A number that is one unknown and a constant names that unknown too: q = m - 100.
  const near=new Map();for(const [n,v] of state.vars)if(v.poly&&v.poly.c&&v.poly.t.size===1){const [[m,a]]=v.poly.t;if(a===1n&&!names.has(m)&&!near.has(m))near.set(m,[n,v.poly.c])}
  const parts=[];let c=p.c;
  for(const [m,a] of p.t){if(near.has(m)&&!names.has(m)){const [n,k]=near.get(m);parts.push([n,a]);c-=a*k;continue}const f=factors(m).map(x=>names.get(x));if(f.includes(undefined))return null;parts.push([f.join(' * '),a])}
  return {c,t:parts};
 }
 // Does a trip add something to a variable, other than one constant step on every trip?
 function gathers(body,path){
  const steps=new Set();let unit=false,more=false;
  (function visit(b,top){for(const s of b){
   if(s.k==='let'&&s.into&&spots_.get(s.into.name)?.includes(s.into.place))more=true;
   if(s.k==='set'&&s.e.k==='binary'&&'+-'.includes(s.e.op)&&path.vars.get(s.name)?.poly&&[s.e.a,s.e.b].some(x=>x.k==='name'&&x.name===s.name)){
    if(top&&s.e.b.k==='num'&&!steps.has(s.name))unit=true;else more=true;steps.add(s.name);
   }
   for(const x of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(x)visit(x,false);
  }})(body,true);
  return more||steps.size>1;
 }
 /* Guesses about a sum that a loop builds up. One trip is followed without any
    claim. If it adds at most A*t + B on trip t, then after t trips twice the sum is
    at most A*(t*t - t) + 2*B*t. The loop keeps only the guesses that it proves. */
 function totals(s,path,moved,at,around){
  const from=serial,zero=at(path),out=[],met=new Set();let r;
  if(!moved.length)return out;
  r=around();
  const t=at(r.top),[time]=[...t.t.keys()];
  const fixed=m=>factors(m).every(x=>x===time||+x.slice(1)<from);
  for(const p of r.end.slice(0,8)){
   const loose=p=>[...p.t.keys()].filter(m=>!fixed(m)),age=m=>Math.max(...factors(m).map(x=>+x.slice(1)));
   // Solve the equations among the facts, the newest unknown first.
   const solved=new Map(),seen=new Set(p.facts.map(f=>f.c+' '+terms(f)));
   const settle=q=>{for(const [m,v] of solved){const a=q.t.get(m);if(a!==undefined)q=add(q,scale(sub(v,atom(m)),a))}return q};
   for(const f of p.facts)if(f.t.size<=5&&seen.has(-f.c+' '+terms(scale(f,-1n)))){
    const q=settle(f),m=loose(q).filter(m=>!m.includes('*')&&big(q.t.get(m))===1n).sort((a,b)=>age(b)-age(a))[0];if(m===undefined)continue;
    const a=q.t.get(m),v=sub(atom(m),scale(q,a));for(const [k,w] of solved){const b=w.t.get(m);if(b!==undefined)solved.set(k,add(w,scale(sub(v,atom(m)),b)))}
    solved.set(m,v);
   }
   for(const n of moved){
    const now=p.vars.get(n)?.poly,was=r.top.vars.get(n)?.poly;if(!now||!was)continue;
    for(const side of [1n,-1n])for(const limit of [false,true]){
     let d=scale(sub(now,was),side),ok=true;
     // d is wanted as an upper bound that only speaks of t and of what the loop leaves alone.
     for(let i=0;i<9;i++){
      if(!limit||i)d=settle(d);
      const ms=loose(d);if(!ms.length)break;
      // One fact may speak of all of it, such as i - 7*q <= 6. Otherwise each part has a limit of its own.
      const all=p.facts.filter(f=>f.t.size<=5&&loose(f).length===ms.length&&ms.every(m=>f.t.get(m)===-d.t.get(m)));
      const f=all.find(f=>f.t.size===ms.length)||all[0];if(f){d=add(d,f);break}
      const m=ms[0],a=d.t.get(m),list=p.facts.filter(f=>f.t.get(m)===(a>0n?-1n:1n)&&f.t.size<=4),g=list.find(f=>f.t.size===1)||list.find(f=>loose(f).length===1);
      if(!g){ok=false;break}d=add(d,scale(g,a>0n?a:-a));
     }
     if(!ok||[...d.t.keys()].some(m=>!fixed(m)))continue;
     // d = A*t + B
     let A=constant(0n),B=constant(d.c);
     for(const [m,a] of d.t){const f=factors(m),k=f.filter(x=>x===time).length;if(k>1){ok=false;break}if(!k)B=add(B,scale(atom(m),a));else{const i=f.indexOf(time),rest=[...f.slice(0,i),...f.slice(i+1)];A=add(A,rest.length?scale(atom(rest.join('*')),a):constant(a))}}
     if(!ok)continue;
     const key=n+side+' '+A.c+' '+terms(A)+' '+B.c+' '+terms(B);if(met.has(key))continue;met.add(key);
     const x0=path.vars.get(n).poly,flat=isConst(A)&&A.c===0n;
     out.push(q=>{
      const t=sub(at(q),zero),x=scale(sub(q.vars.get(n).poly,x0),side),b=times(B,t);
      if(flat)return b?sub(b,x):constant(-1n);
      const tt=times(t,t),a=tt&&times(A,sub(tt,t));return a&&b?sub(add(a,scale(b,2n)),scale(x,2n)):constant(-1n);
     });
    }
   }
  }
  return out.slice(0,24);
 }
 /* The last resort for a long function: every loop gets a share of the effort. One that needs
    more is looked at again with fewer guesses, so that it cannot take from the others. */
 const levels=new Map(),guessing=[Infinity,60,12,0];let few_=Infinity;
 function loop(s,path,log){
  depth++;const old=[most,skipped,brisk,measuring,few_,depth];
  try{
   if(!fn.shares)return looped(s,path,log,!!pace&&(depth>1||!!s.peel));
   for(let i=levels.get(s)||0;;i++){
    levels.set(s,i);most=i+1===guessing.length?old[0]:Math.min(old[0],work+fn.shares/2**(depth-1));few_=guessing[i];
    try{return looped(s,fork(path),log,!!pace&&(depth>1||!!s.peel))}
    catch(e){if(!(e instanceof GiveUp)||i+1===guessing.length||work>=old[0])throw e;[,skipped,brisk,measuring,,depth]=old}
   }
  }finally{[most,,,,few_]=old;depth--}
 }
 /* An outer loop looks at its body again each time that one of its own claims fell, and then
    knows less than before. What did not hold in a loop inside it will not hold now either, so
    that loop starts without it. lost: for each inner loop, what fell in the last round, in
    every visit. This only saves time: what is left is proved as always. */
 let lost=null,round_=0;
 const fallen=(s,n)=>{
  if(!lost)return null;
  let r=lost.get(s);if(!r||r.n!==n)lost.set(s,r={n,round:0,now:null,old:null,visits:0,once:false,below:null});
  if(r.round!==round_){r.old=r.now;r.now=null;r.once=r.visits===1;r.visits=0;r.round=round_}
  r.visits++;return r;
 };
 const calls_here=s=>calls_.some(e=>{if(e.name!==fn.name)return false;let r=false;(function look(x){if(!x||typeof x!=='object'||r)return;if(x===e){r=true;return}for(const v of Object.values(x))if(v&&typeof v==='object')look(v)})(s.body);return r});
 function looped(s,path,log,split,ways=null){
  // For the machine, a short loop is followed trip by trip. Nothing is lost that way.
  // So is one that calls the function again, if the room for that grows as a power: for i in range(3): walk(n - 1, out)
  if(s.k==='for'&&!s.from&&s.count<=8&&(fn.probe?.fault&&!s.body.some(x=>x.body)||!pace&&pacts.some(j=>j.kind.grow)&&calls_here(s))){
   const inside=new Set(path.vars.keys()),now=(j,p)=>j.how==='cell'?counter(p,j.of,j):p.vars.get('$len_'+j.list)?.poly,from=pacts.map(j=>now(j,path)),old=shared;let paths=[path];
   try{for(let i=0;i<s.count&&paths.length;i++){
    for(const p of paths)p.vars.set(s.name,{poly:constant(s.start+BigInt(i))});
    // Each trip so far took no more than the room of one call. This one may have made its call or not.
    shared=[...old,...pacts.flatMap((j,n)=>!from[n]?[]:[p=>(x=>x?sub(x,from[n]):constant(-1n))(now(j,p)),...[i,i+1].map(k=>p=>{const x=j.last&&now(j,p);return x?sub(scale(j.last(p),BigInt(k)),scale(sub(x,from[n]),over_(j))):constant(-1n)})])];
    paths=live(keep(run(s.body,paths,log),inside));if(paths.length>8)paths=join(paths,constants);
   }}finally{shared=old}
   return paths;
  }
  const test=s.k==='for'?null:s.e||always,names=new Set(path.vars.keys()),counted=s.k==='for'&&s.count!==0,sorting=sorts.length?alters(s.body):null,placing=!!sorting&&sorts.some(x=>sorting.has(x.name)&&path.vars.get(x.name)?.len),ghost=fn.probe&&test||counted||test&&(placing||gathers(s.body,path))?'$trips'+s.line+'_'+names.size:null;
  if(split){
   // Whether there is a first trip matters, so look at both.
   const skip=test?assume(test,fork(path),false,blank()):[],enter=test?assume(test,fork(path),true,blank()):[path];
   if(test&&skip.length&&enter.length){if(pace)entered.add(s);return [...keep(skip,names),...looped(s,join(enter,constants)[0],log,false,enter.length>1&&enter.length<=4?enter:null)]}
  }
  if(pace)log.arrive.push({s,facts:path.facts.slice(),vars:new Map(path.vars),reads:path.reads&&new Map(path.reads)});
  if(ghost)path.vars.set(ghost,{poly:constant(0n)});
  /* A loop that goes over an array which it leaves alone and comes to each place once at most:
     what is still to come? That is a part of t, and every trip takes its own element away.
       at     the place of this trip
       go     a number that changes by step in every trip
       left   no more places than this are to come */
  const rests=[],altered=tallies.length?alters(s.body):null,len_=t=>path.vars.get(t.name).len;
  if(altered&&path.open)for(const t of tallies)if(t.scan&&path.open.has(t)&&(!altered.has(t.name)||sorted.has(t.name)&&t.sum)&&rests.length<3){
   const size=len_(t),own_=sorted.has(t.name)&&t.sum&&s.k==='for'&&!s.from&&counted&&isConst(size)?walks_(s,t.name,altered.has(t.name)):null;if(altered.has(t.name)&&!own_)continue;
   const reads=v=>(function look(x){return !!x&&typeof x==='object'&&(x.k==='index'&&x.name===t.name&&x.index.k==='name'&&x.index.name===v||Object.values(x).some(look))})([s.e,s.body]);let w=null;
   if(s.k==='for'){
    if(!counted)continue;const go=p=>p.vars.get(ghost)?.poly;
    if(own_){const [a,b]=own_,n=BigInt(s.count);w={at:p=>{const x=p.vars.get(s.name)?.poly;return x?shift(scale(shift(x,-s.start),a),b):shift(scale(go(p),a),b)},go,step:1n,left:p=>sub(constant(n),go(p)),all:n===size.c,missed:size.c-n<=2n&&n>0n?[0n,1n,size.c-2n,size.c-1n].filter((k,i,l)=>k>=0n&&l.indexOf(k)===i&&((k-b)*a<0n||(k-b)*a>=n)):null}}
    else if(s.from===t.name)w={at:go,go,step:1n,left:p=>sub(size,go(p)),all:true};
    else if(!s.from&&isConst(size))for(const [v,a,b] of placed_(s))if(reads(v)){
     const n=BigInt(s.count),one=a*s.start+b,end=one+a*(n-1n);
     w={at:p=>shift(scale(p.vars.get(s.name)?.poly||shift(go(p),s.start),a),b),go,step:1n,left:p=>sub(constant(n),go(p)),all:(a===1n||a===-1n)&&(one<end?one:end)<=0n&&(one<end?end:one)>=size.c-1n,most:(one<end?one:end)>=0n&&(one<end?end:one)<size.c?size.c-n:null};break;
    }
   }else if(s.k==='while'){
    const v=[...writes(s.body)].find(v=>path.vars.get(v)?.poly&&reads(v)),by=v&&[...strides(s.body,v)];
    if(v&&by.length===1&&(by[0]===1n||by[0]===-1n)){const go=p=>p.vars.get(v)?.poly,v0=go(path),up=by[0]===1n;w={at:go,go,step:by[0],left:up?p=>sub(size,go(p)):p=>shift(go(p),1n),all:up?prove(path,scale(v0,-1n)):prove(path,shift(sub(v0,size),1n))}}
   }
   if(!w)continue;
   const r={name:t.name,of:t,sum:t.sum,op:t.op,c:t.c,mates:[],here:{name:t.name,of:t,sum:true,mates:[],here:true}};
   if(altered.has(t.name))r.orig=true;
   if(w.all)path.open.set(r,path.open.get(t));else if(w.missed&&BigInt(w.missed.length)===size.c-BigInt(s.count))count_(path,r,w.missed.reduce((x,k)=>sub(x,glance(path,t.name,constant(k))),path.open.get(t)));else{count_(path,r,fresh());if(!t.sum&&w.most!=null)know(path,shift(sub(path.open.get(r),path.open.get(t)),w.most))}   // the places that it leaves out
   rests.push({r,t,...w});
  }
  // A trip starts: the element of its place is one of those to come.
  const take=ps=>{for(const p of ps)for(const {r,t,at} of rests){
   const i=at(p);p.open.delete(r.here);if(!prove(p,i)||!prove(p,shift(sub(len_(t),i),-1n)))continue;
   const key=t.name+' '+i.c+' '+terms(i),a=p.vars.get(t.name);let x=s.from===t.name?p.vars.get(s.name).poly:look(p,t.name,i);if(sorted.has(t.name))spelled.set(key,i);
   if(!x){x=fresh();if(a.cells)describe(p,x,{lo:a.cells[0],hi:a.cells[1]})}
   const low=lowest(p,t);if(low!==undefined)know(p,shift(x,-low));
   (p.reads??=new Map()).set(key,x);p.open.set(r.here,x);
   if(t.sum&&low!==undefined&&low>=0n)know(p,sub(p.open.get(r),x));
  }return ps};
  // And at its end, that element is behind us.
  const leave=(ps,from)=>{for(const p of ps)for(const {r,t,go,step,left} of rests){
   const x=p.open.get(r.here),was=p.open.get(r),d=go(p)&&sub(go(p),from.get(r));p.open.delete(r.here);
   if(d&&isConst(d)&&d.c===0n&&s.k==='while')continue;
   if(!x||!was||!d||!isConst(d)||d.c!==step){count_(p,r,fresh());continue}
   if(t.sum){count_(p,r,sub(was,x));continue}
   const is=passes(p,t,x),now=is===null?fresh():shift(was,is?-1n:0n);if(is===null){know(p,sub(was,now));know(p,shift(sub(now,was),1n))}
   count_(p,r,now);know(p,sub(left(p),now));
  }return ps};
  const places=p=>new Map(rests.map(({r,go})=>[r,go(p)]));
  // Behind the last place nothing is left.
  const over=ps=>{if(!rests.length)return ps;for(const p of ps){p.open=new Map(p.open);for(const {r,left} of rests){const x=p.open.get(r);if(x&&prove(p,scale(left(p),-1n))){know(p,x);know(p,scale(x,-1n))}p.open.delete(r);p.open.delete(r.here)}}return ps};
  const inside=new Set(path.vars.keys()),trip=ps=>{if(placing)ps.forEach(stretch);if(ghost)for(const p of ps)p.vars.set(ghost,{poly:shift(p.vars.get(ghost).poly,1n)});if(pace)for(const p of ps){const c=serials.get(s);p.vars.set(c,{poly:shift(p.vars.get(c).poly,1n)})}return ps};
  const moved=[...writes(s.body),...spots.length?[...spots_].flatMap(([n,ks])=>alters(s.body).has(n)?ks.map(k=>spot_of(n,k)):[]):[]].filter(n=>path.vars.get(n)?.poly),inner=pace?within(s.body):[],counters=pace?[s,...inner].map(x=>serials.get(x)):[],changed=[...moved,...ghost?[ghost]:[],...counters];
  const counting=ps=>{if(s.counter)for(const p of ps)span(s.counter.of,p,p.vars.get(s.counter.name)?.poly);return ps};
  let before=path,within_=pace&&s.peel&&test&&!assume(test,fork(path),true,blank()).length?0:null;
  if(!pace||s.peel)if(test&&(ways&&pace||!assume(test,fork(path),false,blank()).length)){
   // The first trip always happens. Start the induction after it.
   const from_=places(path),first=leave(trip(keep(run(s.body,take(counting(ways&&pace?ways.flatMap(p=>{const q=fork(p);if(ghost)q.vars.set(ghost,{poly:constant(0n)});return assume(test,q,true,log)}):assume(test,fork(path),true,log))),log),inside)),from_);
   if(!first.length){mark('stops',s,true,log);why.set(s,{line:s.line,self:s.self,falls:[],once:true});return []}
   // A few more trips, one by one: does the test fail for sure before long?
   if(pace&&!inner.length&&within_===null){
    let ps=first,n=1;for(;n<=4;n++){ps=ps.flatMap(p=>assume(test,fork(p),true,blank()));if(!ps.length||ps.length>6||n===4)break;ps=trip(keep(run(s.body,counting(ps),blank()),inside))}
    if(!ps.length)within_=n;
   }
   path=join(first,constants)[0];
  }
  // From 1 up it ends for sure, and it starts there.
  const ground=test&&Known.grounded(s),grounded=ground&&path.vars.get(ground.x)?.poly&&prove(path,shift(path.vars.get(ground.x).poly,-1n));
  let deals=[];
  const flagged=test&&test!==always&&(function flag(e){return e.k==='logic'?flag(e.a)||flag(e.b):e.op==='=='&&(e.a.k==='num'||e.b.k==='num')})(test);
  const head=()=>{
   const h=fork(path);
   // The state in which the loop starts is an example of any state at its head.
   examples(h);const news=[];
   for(const n of changed){const v=h.vars.get(n),x=fresh();news.push([v.poly,x]);h.vars.set(n,{...v,poly:x})}
   h.models=h.models.map(e=>{const v=new Map(e.v);for(const [q,x] of news){for(const m of q.t.keys())for(const f of factors(m))if(!v.has(f))v.set(f,0n);v.set([...x.t.keys()][0],weigh(v,q))}return {v,n:e.n,mine:true}});
   for(const n of changed){const v=h.vars.get(n);if(v.p)describe(h,v.poly,decl(v.p))}
   const altered_=altered||(h.reads?.size?alters(s.body):null);
   for(const k of [...h.reads?.keys()||[]])if(altered_.has(k.split(' ')[0]))h.reads.delete(k);if(h.open)for(const t of h.open.keys())if(altered.has(t.name))count_(h,t,fresh());for(const {r} of rests)count_(h,r,fresh());
   if(sorts.length){for(const n of sorting)renew(h,n);h.owed=[...(h.owed||[]).filter(f=>!sorting.has(f.a)),...deals.map(f=>f(h))]}
   return h;
  };
  // A trip begins in state h.
  const opens=(h,trial)=>{let start;
   if(test)start=counting(assume(test,fork(h),true,trial));
   else{
    const p=fork(h),x=fresh();let from=null;
    if(s.from){from=p.vars.get(s.from);if(!from?.len)throw new GiveUp()}
    if(from){if(from.text)describe(p,x,{lo:0n,hi:255n});else if(from.cells)describe(p,x,{lo:from.cells[0],hi:from.cells[1]})}
    else describe(p,x,{lo:s.start,hi:s.start+BigInt(Math.max(0,s.count-1))});
    if(counted){   // this is trip t, counted from zero, and i is start + t
     const t=p.vars.get(ghost).poly,end=from?from.len:constant(BigInt(s.count));know(p,t);know(p,shift(sub(end,t),-1n));
     if(!from){know(p,sub(x,shift(t,s.start)));know(p,sub(shift(t,s.start),x))}
    }
    // In the first trips the number itself is known.
    if(from&&from.len)element(p,x,s.from,ghost?p.vars.get(ghost).poly:fresh());
    p.vars.set(s.name,{poly:!from&&sorts.length&&counted&&isConst(p.vars.get(ghost).poly)?shift(p.vars.get(ghost).poly,s.start):x});start=s.count===0?[]:[p];if(start.length)span(spot(s),p,x);
   }
   return start;
  };
  /* What does a trip do to the facts about the arrays that count? Two trips are followed, one after
     the other. What moves by the same step in both is taken to move like that in every trip. This
     is a guess: the loop keeps only what it proves. */
  function dealt(path){
   const known=serial,t0=path.vars.get(ghost)?.poly;if(!t0)return [];
   const next=p=>{const from_=places(p);return leave(trip(keep(run(s.body,take(opens(p,blank())),blank()),inside)),from_)[0]};
   const one=next(fork(path)),two=one&&next(fork(one));if(!two)return [];
   const old=q=>[...q.t.keys()].every(m=>factors(m).every(x=>+x.slice(1)<known)),out=[];
   for(const f of two.owed||[])if(sorting.has(f.a)){
    const g=one.owed.find(g=>same_fact(f,g));if(!g||!ends_.every(k=>old(g[k])))continue;
    const by=ends_.map(k=>[0n,1n,-1n].find(d=>eq_(two,f[k],shift(g[k],d)))??(k==='hi'&&prove(two,shift(sub(f.hi,g.hi),-1n))?1n:undefined));if(by.includes(undefined))continue;
    const deal=p=>{const t=shift(sub(p.vars.get(ghost).poly,t0),-1n),r={...f};ends_.forEach((k,i)=>r[k]=add(g[k],scale(t,by[i])));return r},now=deal(path);
    // It holds at the start if it is known there, or if it says nothing there.
    if(path.owed?.some(h=>holds_(path,now,h))||f.kind==='most'&&prove(path,sub(now.lo,now.hi))||f.kind==='least'&&eq_(path,now.from,now.to)&&(lowest(path,{name:f.a})??-1n)>=0n)out.push(deal);
   }
   return out;
  }
  // Follow one trip that starts from any state where the claims hold.
  function around(known,full=brisk){
   const old=brisk;brisk=full;try{return round(known)}finally{brisk=old}
  }
  function round(known){
   const h=head(),trial=blank();
   // Of several bounds on one expression only the tightest says anything.
   const tight=new Map();
   for(const c of known){const p=c(h),k=terms(p),old=tight.get(k);if(!old||p.c<old.c)tight.set(k,p)}
   for(const p of tight.values())know(h,p);
   const top=fork(h);let start=opens(h,trial);
   const from_=places(top);if(rests.length)start=take(start);
   const begin=start.map(fork),gone=[];
   // A trip that surely fails the next test, such as one that clears a flag, was the last one.
   const end=leave(trip(run(s.body,start,trial)),from_).filter(p=>!flagged||assume(test,fork(p),true,blank()).length||(gone.push(p),false));
   const holds=c=>end.every(p=>{
    const was=c(top),now=c(p),d=sub(now,was);
    return isConst(d)&&d.c>=0n||prove(p,now);
   });
   const failed=deals.filter(f=>!end.every(p=>{const want=f(p);return p.owed?.some(g=>holds_(p,want,g))}));
   return {trial,top,begin,end,gone,kept:known.filter(holds),failed};
  }
  const guesses=[],asked=measuring;measuring=false;
  if(placing){path=stretch(hoped(path,sorting));deals=dealt(path)}
  if(ghost){
   const t0=path.vars.get(ghost).poly,t=p=>p.vars.get(ghost).poly;guesses.push(p=>sub(t(p),t0));
   for(const n of moved){
    const x0=path.vars.get(n).poly;
    for(const d of [...strides(s.body,n)].slice(0,3)){const f=p=>sub(sub(p.vars.get(n).poly,x0),scale(sub(t(p),t0),d));guesses.push(f,p=>scale(f(p),-1n))}
   }
  }
  if(ghost&&!fn.brief&&!(s.tells&&!pace))guesses.unshift(...totals(s,path,moved,p=>p.vars.get(ghost).poly,()=>around(guesses.filter(c=>prove(path,c(path))))));
  if(pace)for(const x of [s,...inner]){   // what a trip costs, a quantity pays for
   const c=serials.get(x),c0=path.vars.get(c).poly;
   // Twice the quantity pays for work that halves on every trip.
   if(x!==s)for(const g of gauge(s).slice(0,6)){const g0=g(path);if(g0)guesses.unshift(p=>{const now=g(p);return now?sub(add(c0,scale(g0,2n)),add(p.vars.get(c).poly,scale(now,2n))):constant(-1n)})}
   for(const g of new Set([...gauge(x),...gauge(s)].slice(0,16))){const g0=g(path);if(!g0)continue;for(const d of x===s?[0n]:[0n,1n]){
    if(d&&!ghost)continue;
    guesses.unshift(p=>{const now=g(p);return now?sub(add(add(c0,g0),d?scale(sub(p.vars.get(ghost).poly,path.vars.get(ghost).poly),d):constant(0n)),add(p.vars.get(c).poly,now)):constant(-1n)});
   }}
  }
  // while i < count[v]: that element stays as it is.
  if(!pace&&altered&&s.k==='while'&&s.e?.k==='binary'&&/^[<>]/.test(s.e.op)&&[s.e.a,s.e.b].some(x=>x.k==='index'&&!altered.has(x.name))&&[s.e.a,s.e.b].every(x=>x.k==='index'?plainly(x.index):plainly(x))){
   const at=e=>p=>value(e,fork(p),blank()),[low,high]=s.e.op[0]==='<'?[at(s.e.a),at(s.e.b)]:[at(s.e.b),at(s.e.a)];guesses.push(p=>{const x=low(p),y=high(p);return x&&y?sub(y,x):constant(-1n)});
  }
  if(pace)for(const g of gauge(s))if(g(path))guesses.push(p=>g(p)??constant(-1n),p=>{const x=g(p);return x?shift(x,1n):constant(-1n)});
  if(s.e&&apart(s.e)){
   const at=n=>p=>p.vars.get(n).poly,below=moved.slice(0,4).filter(n=>prove(path,scale(at(n)(path),-1n)));
   for(const n of below){guesses.push(p=>scale(at(n)(p),-1n));for(const m of below)if(m!==n)guesses.push(p=>sub(scale(at(m)(p),2n),at(n)(p)))}   // one of them is twice as far from 0
  }
  // Two numbers that a test wants to be different often stay on their own sides.
  if(!pace&&s.e&&apart(s.e))for(const g of gauge(s).slice(0,6))if(g(path))guesses.push(p=>{const x=g(p);return x?shift(x,-1n):constant(-1n)});
  if(!pace)for(const g of together(moved)){const g0=g(path),f=p=>sub(g(p),g0);guesses.unshift(f,p=>scale(f(p),-1n))}
  guesses.push(...claims(moved,path,constants,true));
  // A loop that the compiler wrote itself says what holds in it. That is proved like any guess, and nothing else is tried.
  if(s.tells&&!pace)guesses.splice(0,Infinity,...s.tells.flatMap(e=>{
   // The best element so far: on one side of the first one, and in the range of all.
   if(e.k==='best'){const x=p=>p.vars.get(e.name)?.poly??constant(-1n),x0=x(path),cells=path.vars.get(s.from)?.cells;return [p=>sub(x(p),x0),p=>sub(x0,x(p)),...cells?[p=>shift(x(p),-cells[0]),p=>shift(scale(x(p),-1n),cells[1])]:[]]}
   if(e.a?.k!=='trips'&&e.b?.k!=='trips')return kept(e)||[];
   const t0=ghost&&path.vars.get(ghost).poly,side=x=>x.k==='trips'?p=>sub(p.vars.get(ghost).poly,t0):p=>p.vars.get(x.name)?.poly??constant(-1n);
   return ghost?[p=>sub(side(e.a)(p),side(e.b)(p))]:[];
  }));
  if(path.open)for(const [t,g0] of path.open)if(t.given&&altered.has(t.name))guesses.unshift(p=>sub(g0,p.open.get(t)));
  if(rests.length||altered&&path.open)for(const t of new Set([...tallies.filter(t=>t.scan&&path.open?.has(t)&&altered.has(t.name)),...rests.map(x=>x.r)])){
   const g0=path.open.get(t),t0=ghost&&path.vars.get(ghost).poly,gone=p=>sub(p.open.get(t),g0),both=f=>guesses.unshift(f,p=>scale(f(p),-1n));
   if(!t.of&&ghost)for(const k of t.sum?t.steps:[-1n]){const f=p=>sub(gone(p),scale(sub(p.vars.get(ghost).poly,t0),k));if(t.sum)both(f);else guesses.unshift(f)}
   if(t.sum){if(!t.of)both(gone);
    for(const n of (t.of?moved:t.mates.filter(n=>moved.includes(n))).slice(0,5)){const v0=path.vars.get(n).poly,d=p=>sub(p.vars.get(n).poly,v0);both(t.of?p=>add(d(p),gone(p)):p=>sub(d(p),gone(p)));if(t.of)both(p=>sub(d(p),gone(p)))}}
   // The loop goes on because it found none, and no more can come than there are places ahead.
   if(t.of&&!t.sum){const {left}=rests.find(x=>x.r===t);guesses.unshift(gone,p=>sub(left(p),p.open.get(t)))}
   // for v in range(n): if deg[v] == 0: append(queue, v). Each place goes into the list or is one of those that were passed.
   if(t.of&&!t.sum&&ghost)for(const n of t.of.mates)if(moved.includes(n)){const v0=path.vars.get(n).poly;guesses.unshift(p=>add(sub(sub(p.vars.get(ghost).poly,t0),sub(p.vars.get(n).poly,v0)),gone(p)))}
   // As long as nothing was found, all that are left are still to come.
   if(t.of&&!t.sum)for(const n of t.of.spots||[])if(moved.includes(n)){const v0=path.vars.get(n).poly,k=t.of.size;for(const side of [1n,-1n])guesses.unshift(p=>add(scale(sub(p.vars.get(n).poly,v0),side*k),gone(p)))}
  }
  // count[v] += count[v - 1]: what the last trip wrote and all that is still to come stay the same together.
  if(placing&&s.k==='for'&&!s.from&&ghost)for(const x of sorts)if(sorting.has(x.name)){
   const w=walks_(s,x.name,true);if(!w)continue;const last=p=>glance(p,x.name,shift(scale(shift(p.vars.get(ghost).poly,-1n),w[0]),w[1])),before=w[1]-w[0],cells=path.vars.get(x.name)?.cells;
   // total += count[v]; count[v] = total. Before the first trip nothing was written. No program can see place -1, so it may hold 0.
   if(before===-1n&&!path.whole?.has(x.name)&&path.vars.get(x.name)?.len&&(least_.get(x.name)??0n)<=0n&&(!cells||(cells[0]??0n)<=0n&&(cells[1]??0n)>=0n)){
    for(const k of [...path.reads?.keys()||[]])if(k.startsWith(x.name+' ')&&!(spelled.has(k)&&prove(path,spelled.get(k))))path.reads.delete(k);
    const at=constant(-1n);spelled.set(place_(x.name,at),at);(path.reads??=new Map()).set(place_(x.name,at),nil);
   }
   if(before<-1n||!prove(path,shift(sub(path.vars.get(x.name).len,constant(w[1]-w[0])),-1n)))continue;
   for(const {r} of rests)if(r.sum){const all=p=>add(last(p),p.open.get(r)),g0=all(path);guesses.unshift(p=>sub(g0,all(p)))}
  }
  if(path.open)for(const [t,g0] of path.open)for(const n of t.mates){if(t.sum)continue;
   const v0=path.vars.get(n)?.poly;if(!v0||!altered.has(t.name)&&!moved.includes(n))continue;
   const all=p=>sub(add(p.vars.get(n).poly,p.open.get(t)),add(v0,g0));guesses.unshift(p=>scale(all(p),-1n),all);
  }
  // at = i, and i moves on: what was kept stays behind.
  (function kept(b){for(const x of b){
   if(x.k==='set'&&x.e.k==='name'&&x.name!==x.e.name&&moved.includes(x.name)&&moved.includes(x.e.name)&&path.vars.get(x.name)?.poly&&path.vars.get(x.e.name)?.poly){
    const u=x.name,v=x.e.name;guesses.unshift(p=>shift(sub(p.vars.get(v).poly,p.vars.get(u).poly),-1n),p=>shift(sub(p.vars.get(u).poly,p.vars.get(v).poly),-1n));
   }
   for(const y of [x.body,x.yes,x.no])if(Array.isArray(y))kept(y);
  }})(s.body);
  // A search that goes round an array stays inside.
  for(const {name,i} of ring_(s)){const n=path.vars.get(name)?.len;if(n&&path.vars.get(i)?.poly)guesses.unshift(p=>p.vars.get(i).poly,p=>shift(sub(n,p.vars.get(i).poly),-1n))}
  // What the source says is kept on every trip comes first.
  const said=(s.keeps||[]).map(c=>({c,parts:kept(c.e)}));
  const tried=guesses.slice(0,Math.min(few_,pace?120:limits.candidates)),record=fallen(s,guesses.length),gone_=record?.old;
  let known=[...said.flatMap(x=>x.parts||[]),...tried.filter((_,i)=>!gone_?.has(i))].filter(c=>prove(path,c(path)));
  const first_=record&&new Set(known),outer=[lost,round_],below=record?.once&&record.below||new Map();let turn_no=record?.last||0;
  // One round of this loop, in which the loops inside may use what fell in the round before.
  const pass=(known,full)=>{[lost,round_]=[below,++turn_no];try{return around(known,full)}finally{[lost,round_]=outer}};
  for(;;){
   const missed=skipped;skipped=false;
   let {trial,top,begin,end,gone,kept,failed}=pass(known,true);const again=skipped&&!brisk;skipped=missed||skipped&&brisk;
   if(failed.length)deals=deals.filter(f=>!failed.includes(f));
   if(kept.length<known.length||failed.length){known=kept;continue}
   if(record){
    const still=new Set(known),out=new Set(gone_||[]);tried.forEach((c,i)=>{if(first_.has(c)&&!still.has(c))out.add(i)});
    record.now=record.now?new Set([...record.now].filter(i=>out.has(i))):out;record.below=below;record.last=turn_no;
   }
   if(again)({trial,top,begin,end,gone}=around(known));
   if(asked){measuring=true;({trial,top,begin,end,gone}=around(known))}
   if(pace)hurry(s,{path,top,begin,end:[...end,...gone],known,trial,inner,moved,peeled:path!==before,few:within_,plus:!!grounded,rests_:rests,altered_:altered,ghost});
   for(const {c,parts} of said)mark('holds',c,!!parts&&parts.every(x=>known.includes(x)&&prove(before,x(before))),trial);
   if(test){
    // A loop that no test can leave does not run out of trips either, so do not look for a reason.
    // Unless the question is about a bad operation: that ends a run as well.
    const shut=!fn.probe?.fault&&!!end.length&&!gone.length&&!assume(test,fork(top),false,blank()).length;
    let round_ring=null,ok=!shut&&descends(s,top,begin,end,known,m=>why.set(s,{line:s.line,self:s.self,falls:m.map(x=>{const r=render(x,top);return r&&x.until?{...r,until:true}:r}),later:path!==before}));
    // Every number falls below where it began, whatever its remainder.
    if(!ok&&!shut&&!s.decreases){const d=Known.descent(s)||grounded&&ground;if(d&&(d===ground||d.floor||begin.every(p=>prove(p,top.vars.get(d.x).poly)))){ok=true;why.set(s,{line:s.line,self:s.self,falls:[],classes:{x:d.x,M:d.M,within:d.J},later:path!==before})}
     // It looks for a number with a property that every large prime has.
     else if((round_ring=circles(s,path,top,begin,end,altered||new Set())))ok=true,why.set(s,{line:s.line,self:s.self,falls:[],ring:round_ring,later:path!==before});
     else{const k=Lower()?.hunt(s,output);if(k){ok=true;why.set(s,{line:s.line,self:s.self,falls:[],prime:k,later:path!==before})}}}
    mark('stops',s,ok,trial);
   }
   fold(trial,log);
   // A loop that surely starts a trip, and can finish none, is never left.
   const stuck=!test&&!end.length&&(s.from?prove(path,shift(path.vars.get(s.from).len,-1n)):s.count>0);
   // A for loop is left after its last trip.
   if(counted){const left=sub(s.from?path.vars.get(s.from).len:constant(BigInt(s.count)),top.vars.get(ghost).poly);know(top,left);know(top,scale(left,-1n))}
   const out=over(test?[...assume(test,fork(top),false,blank()),...gone]:stuck?[]:[top]);
   if(fn.probe?.explain&&test&&!out.length&&![...trial.never.values()].includes(false))why.set(s,{line:s.line,self:s.self,...smallest(known,around)});
   return keep(out,names);
  }
  /* Every trip goes on by the same number of places, round and round, and that number has no factor in common with
     the size of the array. So it comes to every place, and one of them ends the loop: nobody changes the array in
     here, and the count says that it has such an element. Returns the size, which is the most trips. (Growth.lean: search_ends) */
  function circles(s,path,top,begin,end,altered){
   for(const {name,op,c,i,by,size} of ring_(s)){
    const a=path.vars.get(name),n=a?.len&&isConst(a.len)?a.len.c:null,t=tallies.find(t=>!t.sum&&!t.of&&t.name===name&&t.op===inverse[op]&&t.c===c),x=top.vars.get(i)?.poly;
    if(n===null||n<1n||!t||!x||altered.has(name)||!path.open?.has(t)||t.size!==n||size!==null&&size!==n)continue;
    if(!begin.every(p=>prove(p,x)&&prove(p,shift(scale(x,-1n),n-1n)))||!prove(path,shift(path.open.get(t),-1n)))continue;
    const rest=v=>((v%n)+n)%n;let k=by===null?null:rest(by),same=true;
    if(by===null){
     // A trip that leaves the loop need not go on.
     const ds=end.filter(p=>assume(s.e,fork(p),true,blank()).length).map(p=>[p,sub(p.vars.get(i).poly,x)]),d=ds.find(([,d])=>isConst(d))?.[1];if(!d)continue;
     // A path that begins again at 0 goes from n - k to 0, so it goes on by k as well.
     k=rest(d.c);same=ds.every(([p,d])=>isConst(d)?rest(d.c)===k:[k,k-n].some(v=>prove(p,shift(d,-v))&&prove(p,shift(scale(d,-1n),v))));
    }
    else if(by<0n&&!begin.every(p=>prove(p,shift(x,by))))same=false;   // a remainder of a number below 0
    if(same&&k!==null&&(n===1n||gcd(k,n)===1n))return {name,n};
   }
   return null;
  }
  /* How many trips can there be? m is a quantity that is at least 1 when a trip starts.
       step     a trip lowers m by d or more                 m/d trips
       shrink   a trip leaves at most (k-1)/k of m           about log m
       grow     x at least doubles and never passes r        about log r
       root     x rises, and x*x never passes r              about sqrt r
     and for a loop inside, whose trips a quantity pays for:
       paid     all its trips together, in all trips of this loop, are at most m + d for each trip of this one. */
  function hurry(s,{path,top,begin,end,known,trial,inner,moved,peeled,few,plus,rests_,altered_,ghost}){
   // A number that gets its own value again has not moved.
   moved=moved.filter(n=>!end.every(p=>{const d=sub(p.vars.get(n).poly,top.vars.get(n).poly);return isConst(d)&&d.c===0n}));
   const falls=[],met=new Set(),shown=p=>render(p,top);
   const tell=(kind,m,more={})=>{const text=shown(m);if(!text||text.t.some(([n])=>n.includes('$trips')))return false;const key=kind+text.c+text.t+(more.d??'')+(more.by??'')+(more.k??'')+(more.speed?more.speed.c+' '+more.speed.t:'');if(!met.has(key)){met.add(key);falls.push({kind,m:text,...more})}return true};
   const all=(ps,f)=>ps.every(f);
   const ring=test&&altered_&&circles(s,path,top,begin,end,altered_);if(ring)falls.push({kind:'step',m:{c:ring.n,t:[]},d:1n});
   for(const g of gauge(s))if(g.count&&g(top)&&g(path)&&all(begin,p=>prove(p,shift(g(top),-1n)))&&all(end,p=>g(p)&&prove(p,shift(sub(g(top),g(p)),-1n)))){const most=limit(path,g(path),1n);if(most!==null&&most!==undefined&&most>=0n)falls.push({kind:'step',m:{c:most,t:[]},d:1n})}
   const base=[...gauge(s).filter(g=>g(top)),...known.filter(c=>{const p=c(top),x=p.t.size<=3&&shown(p);return x&&!x.t.some(([n])=>n.includes('$trips'))}).slice(0,60),
    ...gauge(s).slice(0,3).flatMap(g=>moved.slice(0,6).map(n=>p=>{const x=g(p);return x&&add(x,p.vars.get(n).poly)}))];
   // A number that is never above 0 can fall towards 0 as well.
   if(s.e&&apart(s.e))for(const n of moved.slice(0,4)){const g=p=>scale(p.vars.get(n).poly,-1n);if(all(begin,p=>prove(p,g(top))))base.push(g)}
   // Two variables that take turns: then their sum falls.
   const singles=known.filter(c=>{const p=c(top);return p.t.size===1&&[...p.t.values()][0]===1n&&moved.some(n=>sub(p,top.vars.get(n).poly).t.size===0)}).slice(0,6);
   for(const [i,a] of singles.entries())for(const b of singles.slice(i+1))base.push(p=>add(a(p),b(p)));
   for(const g of base){
    if(falls.length>12)break;
    const was=g(top);if(!was||isConst(was))continue;
    const up=[0n,1n,2n].find(k=>all(begin,p=>prove(p,shift(was,k-1n))));if(up===undefined)continue;
    const m=shift(was,up),now=end.map(p=>shift(g(p),up));
    if(!all(end,(p)=>prove(p,sub(m,now[end.indexOf(p)]))))continue;
    const k=[2n,3n,4n].find(k=>all(end,(p)=>prove(p,sub(scale(m,k-1n),scale(now[end.indexOf(p)],k)))));
    if(k&&!prove(top,shift(scale(m,-1n),k)))tell('shrink',m,{k});
    const by=d=>all(end,p=>prove(p,shift(sub(m,now[end.indexOf(p)]),-d)));
    if(by(1n)){
     let d=1n;for(const c of constants)if(c>d&&by(c))d=c;
     tell('step',m,{d});
     // Steps as long as another variable, one that this loop leaves alone.
     for(const n of scalars(top))if(!moved.includes(n)&&!isConst(top.vars.get(n).poly)){
      const x=top.vars.get(n).poly;
      if(all(begin,p=>prove(p,shift(x,-1n)))&&all(end,p=>prove(p,sub(sub(m,now[end.indexOf(p)]),x)))){
       const xx=times(x,x),square=xx&&all(end,p=>prove(p,sub(sub(m,now[end.indexOf(p)]),xx)));tell('step',m,{d:1n,by:n,...square?{square}:{}});
      }
     }
    }
   }
   // Up and then down: g gains at most v in a trip, and v falls by 1 or more in every trip (thrown in Theory.lean).
   for(const g of gauge(s).slice(0,4)){
    const was=g(top);if(!was||isConst(was)||falls.length>12||!all(begin,p=>prove(p,shift(was,-1n))))continue;
    for(const n of moved)for(const d of [1n,-1n]){
     const v=p=>scale(p.vars.get(n).poly,d),now=v(top);if(!all(end,p=>prove(p,shift(sub(now,v(p)),-1n))))continue;
     // Or k * v, which falls by k or more.
     for(const k of [1n,...[...constants].filter(k=>k>1n).slice(0,3)]){
      const u=scale(now,k),c=[0n,1n,2n].find(c=>all(end,p=>g(p)&&prove(p,shift(sub(add(was,u),g(p)),c)))),speed=c!==undefined&&shown(shift(u,c));
      if(speed){let d=1n;for(const z of [...constants,...strides(s.body,n)]){const c=z<0n?-z:z;if(c>d&&all(end,p=>prove(p,shift(sub(now,v(p)),-c))))d=c}tell('throw',was,{speed,d:d*k});break}
     }
    }
   }
   // The part of a quantity that this loop leaves alone: n in n - j*i.
   const own_=new Set(moved.flatMap(n=>[...top.vars.get(n).poly.t.keys()].flatMap(factors))),still=q=>({c:q.c,t:new Map([...q.t].filter(([m])=>!factors(m).some(f=>own_.has(f))))});
   for(const g of gauge(s).slice(0,10)){
    const room=g(top);if(!room)continue;
    for(const n of moved){
     const x=top.vars.get(n).poly;
     for(const e of [0n,1n]){
      const y=shift(x,e),next=p=>shift(p.vars.get(n).poly,e);
      // From x to x * x or more, and x grows by 1 or more: the digits double.
      if(!e&&all(begin,p=>prove(p,x))&&all(end,p=>{const z=next(p),q=times(x,x);return q&&prove(p,shift(sub(z,x),-1n))&&prove(p,sub(z,q))})){
       const fits=r=>render(r,top)&&!isConst(r)&&![...r.t.keys()].some(m=>factors(m).some(f=>x.t.has(f)||own_.has(f)||![...top.vars].some(([k,v])=>(v.poly||v.len)?.t.has(f))));
       for(const r of [add(room,x),add(room,times(x,x)||x),still(room)])if(fits(r)&&all(begin,p=>prove(p,sub(r,x)))){tell('square',r,{x:n,e});break}
       // The same where x * i is at most r, for a number i that this loop leaves alone.
       for(const i of scalars(top)){const y=top.vars.get(i).poly,u=!moved.includes(i)&&!isConst(y)&&times(x,y),r=u&&add(room,u);if(r&&fits(r)&&all(begin,p=>prove(p,shift(y,-1n))&&prove(p,sub(r,u))))tell('square',r,{x:n,e,by:i})}
      }
      if(!all(begin,p=>prove(p,shift(y,-1n))))continue;
      if(!all(end,p=>prove(p,sub(next(p),y))))continue;
      // r is what the test compares with. It stays the same, or it only falls.
      const later=(q,p)=>{const now=new Map(moved.map(n=>[top.vars.get(n).poly,p.vars.get(n).poly]));let out=constant(q.c);for(const [m,a] of q.t){let v=constant(a);for(const f of factors(m)){const w=[...now].find(([x])=>x.t.size===1&&x.c===0n&&x.t.get(f)===1n);if(!w&&own_.has(f))return null;v=v&&times(v,w?w[1]:atom(f))}if(!v)return null;out=add(out,v)}return out};
      for(const [what,r] of [['grow',add(room,x)],['grow',add(room,scale(x,2n))],['grow',still(room)],['root',add(room,times(x,x)||x)]]){
       const seen=render(r,top);if(!seen||isConst(r)&&what==='root'||[...r.t.keys()].some(m=>factors(m).some(f=>x.t.has(f)||![...top.vars].some(([k,v])=>(v.poly||v.len)?.t.has(f)))))continue;
       if([...r.t.keys()].some(m=>factors(m).some(f=>own_.has(f)))&&!all(end,p=>{const q=later(r,p);return q&&prove(p,sub(r,q))}))continue;
       if(what==='grow'){const k=[2n,3n,4n].find(k=>all(end,p=>prove(p,sub(scale(next(p),k-1n),scale(y,k)))));if(k&&all(begin,p=>prove(p,shift(sub(r,x),0n))))tell('grow',shift(r,e),{k,x:n,e})}
       else if(all(begin,p=>prove(p,sub(r,times(x,x))))&&all(end,p=>prove(p,shift(sub(next(p),y),-1n))))tell('root',r);
      }
      // x doubles, and x*i is at most r, for a number i that this loop leaves alone.
      if(!e)for(const i of scalars(top)){
       const y=top.vars.get(i).poly,u=!moved.includes(i)&&!isConst(y)&&times(x,y),r=u&&add(room,u);if(!u||isConst(r)||[...r.t.keys()].some(m=>factors(m).some(f=>own_.has(f)||![...top.vars].some(([k,v])=>(v.poly||v.len)?.t.has(f)))))continue;
       if(all(begin,p=>prove(p,shift(y,-1n))&&prove(p,sub(r,u)))&&all(end,p=>prove(p,sub(next(p),scale(x,2n)))))tell('grow',r,{k:2n,x:n,e,by:i});
      }
      break;
     }
    }
   }
   /* What the elements add up to has no name, but it is at most a number that has one: v <= a * n + b, for a length or an
      input n that this loop leaves alone. */
   const sums=tallies.filter(t=>t.sum&&path.open?.has(t)),roofs=(v,at=path)=>{
    const names=[null,...[...top.vars].filter(([n,x])=>x.len&&!isConst(x.len)).map(([,x])=>x.len),...scalars(top).filter(n=>!n.includes('$')&&!moved.includes(n)).map(n=>top.vars.get(n).poly)].slice(0,8);
    for(const n of names)for(const t of sums)for(const b of new Set([0n,t.fill?.k==='num'?t.fill.v*t.size:0n]))for(const a of n?new Set([1n,...t.steps||[]]):[0n]){const m=n?shift(scale(n,a),b):constant(b);if(a>=0n&&prove(at,sub(m,v))&&shown(m))return m}
    return null;
   };
   // No element is below 0, so none is more than all of them together, at the start of any trip.
   const any=fork(top);if(s.k==='for'&&ghost)know(any,sub(s.from?top.vars.get(s.from).len:constant(BigInt(s.count)),top.vars.get(ghost).poly));
   const whole=sums.filter(t=>altered_.has(t.name)&&(lowest(top,t)??-1n)>=0n).flatMap(t=>{const m=roofs(top.open.get(t),any);return m?[{name:t.name,m:shown(m)}]:[]});
   if(sums.some(t=>!altered_.has(t.name)))for(const g of gauge(s).slice(0,2)){const was=g(top),v=g(path);if(was&&v&&all(begin,p=>prove(p,shift(was,-1n)))&&all(end,p=>{const x=g(p);return x&&prove(p,shift(sub(was,x),-1n))})){const m=roofs(v);if(m)tell('step',m,{d:1n})}}
   // Trips of the loops inside, paid from a quantity that this loop keeps.
   const paid=new Map(),arrive=trial.arrive;
   for(const x of inner){
    const c=serials.get(x),c0=top.vars.get(c).poly,own=trial.pace.get(x)?.gauges;if(!own?.length)continue;
    const list=[];
    for(const g of [...new Set([...gauge(x),...gauge(s)]),...gauge(s).slice(0,6).map(g=>p=>{const x=g(p);return x&&scale(x,2n)}),
     // i trips while i < n, where i doubles: 2n - i pays for them all.
     ...gauge(s).slice(0,4).map(g=>g.twice).filter(Boolean),
     // while i < count[v]: the elements to come pay for them all.
     ...rests_.filter(({r})=>r.sum).map(({r})=>Object.assign(p=>p.open?.get(r),{sum:r}))]){
     const was=g(top);if(!was)continue;
     const pays=d=>{
      const least=(q,spent,left)=>{   // spent + max(0, left) <= max(0, was) + d
       for(const yes of [true,false]){
        const p=fork(q);p.memo=undefined;know(p,yes?was:shift(scale(was,-1n),-1n));if(!feasible(p))continue;
        const room=shift(sub(yes?was:constant(0n),spent),d);
        if(!prove(p,room)||!prove(p,sub(room,left)))return false;
       }
       return true;
      };
      return end.every(p=>least({vars:p.vars,facts:p.facts},sub(p.vars.get(c).poly,c0),g(p)))&&
       arrive.filter(a=>a.s===x).every(a=>own.some(h=>{const left=h(a);return left&&least(a,sub(a.vars.get(c).poly,c0),left)}));
     };
     const d=[0n,1n,2n,4n].find(pays);
     if(d!==undefined){const all=g.sum&&roofs(path.open.get(g.sum)),m=g.sum?all&&shown(all):shown(was);if(m)list.push({m,d})}
    }
    if(list.length)paid.set(x,list);
   }
   // Does a variable take a new and larger value on every trip?
   const climbs=moved.filter(n=>all(begin,p=>prove(p,top.vars.get(n).poly))&&all(end,p=>prove(p,shift(sub(p.vars.get(n).poly,top.vars.get(n).poly),-1n)))),rises=climbs.filter(n=>all(begin,p=>prove(p,shift(top.vars.get(n).poly,-1n))));
   if(s.k==='for'&&!s.from){if(s.start>=0n)climbs.push(s.name);if(s.start>=1n)rises.push(s.name)}
   const facts=known.map(c=>shown(c(top))).filter(x=>x&&x.t.length&&x.t.length<=3&&!x.t.some(([n])=>n.includes('$trips')));
   // The quantities that pay for a single run of this loop.
   const own=gauge(s).filter(g=>{const was=g(top);return was&&all(begin,p=>prove(p,shift(was,-1n)))&&all(end,p=>g(p)&&prove(p,shift(sub(was,g(p)),-1n)))});
   const mine={falls,paid,rises,climbs,facts,whole,gauges:own,peeled,none:!begin.length||!end.length,idle:!begin.length,few,plus};
   blend(trial.pace,s,mine);
  }
  // Drop every claim that the proof of an endless loop does not need.
  function smallest(all,around){
   const works=cs=>{
    const r=around(cs);
    return r.kept.length===cs.length&&!r.gone.length&&![...r.trial.never.values()].includes(false)&&!assume(test,fork(r.top),false,blank()).length&&r;
   };
   // What only runs with fewer claims does not run.
   let best=all,r=null;const real=new Set(ran);
   try{
    // Halve the list first, then remove one at a time.
    for(let size=Math.ceil(best.length/2);size>=1;size=size>1?Math.ceil(size/2):0)
     for(let i=0;i<best.length;){const less=[...best.slice(0,i),...best.slice(i+size)];if(works(less))best=less;else i+=size}
    r=works(best);
   }catch(e){if(!(e instanceof GiveUp))throw e;return {stays:null}}finally{for(const x of ran)if(!real.has(x))ran.delete(x)}
   // The induction may start after the first trip. Say so unless the claims also hold before it.
   return {stays:r?best.map(c=>render(c(r.top),r.top)):null,later:!best.every(c=>prove(before,c(before)))};
  }
 }
 // Conditions and measures written in the source are sums and products of variables and lengths.
 const plainly=e=>e.k==='num'||e.k==='name'||e.k==='binary'&&'+-*'.includes(e.op)&&plainly(e.a)&&plainly(e.b)||e.k==='call'&&e.name==='len';
 function kept(e){
  if(e.k!=='binary'||!comparisons.has(e.op)||e.op==='!='||!plainly(e.a)||!plainly(e.b))return null;
  const at=x=>p=>value(x,fork(p),blank())??fresh(),l=at(e.a),r=at(e.b);
  const up=p=>sub(r(p),l(p)),down=p=>sub(l(p),r(p));
  return e.op==='<'?[p=>shift(up(p),-1n)]:e.op==='<='?[up]:e.op==='>'?[p=>shift(down(p),-1n)]:e.op==='>='?[down]:[up,down];
 }
 // Is this quantity at least some constant here?
 const floors=()=>[...new Set([...constants].flatMap(k=>[k,-k]))].sort((a,b)=>big(a)<big(b)?-1:1);
 const floored=(p,m)=>isConst(m)||floors().some(k=>prove(p,shift(m,-k)));
 // In dictionary order: some entry falls and has a floor, and none before it rises.
 function falls(p,pairs){
  for(const [was,now] of pairs){
   const d=sub(was,now);
   if(prove(p,shift(d,-1n))&&floored(p,was))return true;
   if(!prove(p,d))return false;
  }
  return false;
 }
 /* Recursion of any shape. Each call must lower a list of measures in
    dictionary order, and the entry that falls must have a floor. Then no chain
    of calls is endless, and each call makes finitely many. A measure is what the
    source says, or is searched for as in descends below. */
 const left_=t=>'the number of elements of '+t.name+' that are '+({'<':'below ','<=':'at most ','>':'above ','>=':'at least ','==':'','!=':'not '})[t.op]+t.c;
 /* Every call may find its own element unmarked, as in: if not seen[v]: visit(v, seen).
    Then only the first run, which others call, may find it marked. What holds at every call
    of the function to itself may be used in all runs but the first. */
 let again__;
 function again_(){
  if(again__!==undefined)return again__;
  const facts=[],met=new Set(),fixed=new Set(fn.params.filter(p=>p.type==='int').map(p=>p.name));for(const n of writes_(body))fixed.delete(n);
  const own=e=>e.k==='num'||e.k==='name'&&fixed.has(e.name)||e.k==='binary'&&own(e.a)&&own(e.b);
  (function look(x){if(!x||typeof x!=='object')return;if(x.k==='index'&&own(x.index))for(const t of marked)if(t.name===x.name){
   const key=t.name+t.op+t.c+JSON.stringify(x.index,(k,v)=>k==='line'?undefined:typeof v==='bigint'?String(v):v);if(met.has(key))return;met.add(key);
   if(marks.sites.every(s=>{
    const q={vars:new Map(fn.params.map((p,i)=>[p.name,s.args[i]])),facts:s.facts.slice()},i=value(x.index,q,blank()),name=s.names?.get(t),v=i&&name&&s.reads.get(name+' '+i.c+' '+terms(i));
    return v&&passes({vars:new Map(),facts:s.facts},t,v)===true;
   }))facts.push({e:{k:'binary',op:t.op,a:{k:'index',name:t.name,index:x.index,line:x.line},b:{k:'num',v:t.c,line:x.line},line:x.line}});
  }for(const v of Object.values(x))if(v&&typeof v==='object')look(v)})(body);
  if(!facts.length)return again__=null;
  const old=fn.begun;fn.begun=facts;try{return again__=analyze(fn,body,decl,output)}finally{fn.begun=old}
 }
 function measured(written){
  // Every call in a statement that some path reaches must have been met.
  const nodes=new Set();let some=false;
  (function visit(stmts){for(const s of stmts)for(const [k,x] of Object.entries(s)){
   if(k==='keeps'||k==='decreases')continue;
   if(k==='arms')x.forEach(a=>visit(a.body));
   else if(Array.isArray(x)&&['body','yes','no'].includes(k))visit(x);
   else(function walk(x){if(Array.isArray(x))x.forEach(walk);else if(x&&typeof x==='object'){if(x.k==='call'&&x.name===fn.name){some=true;if(ran.has(s))nodes.add(x)}Object.values(x).forEach(walk)}})(x);
  }})(body);
  const sites=marks.sites,met=new Set(sites.map(s=>s.e));
  if(!some||[...nodes].some(e=>!met.has(e))||sites.length>400)return null;
  const env=(xs,open)=>({vars:new Map(fn.params.map((p,i)=>[p.name,xs[i]])),facts:[],open}),entry=env(fn.params.map(p=>first.vars.get(p.name)),first.open);
  const paths=sites.map(s=>({vars:new Map(),facts:s.facts,s,to:env(s.args,s.open)}));
  // Asked about some inputs only, the calls may not lead to others.
  if(cases.length&&!paths.every(p=>cases.every(c=>claim(c,{vars:p.to.vars,facts:p.facts.slice()}))))return null;
  if(written){
   if(!written.every(plainly))return {bad:null};
   const at=(e,q)=>value(e,q,blank())??fresh(),bad=paths.find(p=>!falls(p,written.map(e=>[at(e,entry),at(e,p.to)])));
   return bad?{bad:bad.s.line}:{ok:true};
  }
  const terms=fn.params.flatMap(p=>first.vars.get(p.name).len?isConst(first.vars.get(p.name).len)?[]:[{text:'len('+p.name+')',at:q=>q.vars.get(p.name).len}]:[{text:p.name,at:q=>q.vars.get(p.name).poly}]);
  const get=(t,q)=>t.at(q)??fresh(),list=[];
  const size=(p,v)=>prove(p,v)?v:prove(p,scale(v,-1n))?scale(v,-1n):null;
  for(const t of terms)list.push({text:t.text,on:(p,q)=>get(t,q)},{text:'-'+t.text,on:(p,q)=>scale(get(t,q),-1n)});
  for(const t of terms)list.push({text:'the size of '+t.text,on:(p,q)=>size(p,get(t,q)),size:true});
  if(terms.length<=8)terms.forEach((a,i)=>terms.forEach((b,j)=>{
   if(i<j)list.push({text:a.text+' + '+b.text,on:(p,q)=>add(get(a,q),get(b,q))});
   if(i!==j)list.push({text:a.text+' - '+b.text,on:(p,q)=>sub(get(a,q),get(b,q))});
  }));
  for(const t of marked)list.unshift({text:left_(t),on:(p,q)=>q.open?.get(t)??fresh()});
  const rows=list.map(m=>({m,cells:null})),used=[];
  const score=(m,p)=>{   // 2 falls with a floor, 1 does not rise, 0 neither
   const was=m.on(p,entry),now=m.on(p,p.to);if(!was||!now)return 0;
   const d=sub(was,now);if(!prove(p,d))return 0;
   return prove(p,shift(d,-1n))&&(m.size||floored(p,was))?2:1;
  };
  let left=paths.map((p,i)=>i);
  while(left.length){
   let best=null;
   for(const r of rows){
    r.cells??=paths.map(()=>null);
    if(!left.every(i=>(r.cells[i]??=score(r.m,paths[i]))>0))continue;
    const rest=left.filter(i=>r.cells[i]<2);
    if(rest.length<left.length&&(!best||rest.length<best.rest.length))best={rest,text:r.m.text};
    if(best?.rest.length===0)break;
   }
   if(!best){const r=marked.length&&!begun_&&again_()?.measured();return r&&{...r,after:true}}
   left=best.rest;used.push(best.text);
  }
  return {ok:true,used};
 }
 /* Every trip must lower a tuple of bounded measures in dictionary order.
    Each round removes the paths that strictly lower one measure, provided no
    remaining path raises it. */
 /* Up and then down: x += y and y -= 1. A number v that falls on every trip gets below 0 at
    some time and stays there. So max(v, 0) falls until it is 0, and only the trips after that
    are left. What is known there may let something else fall (phases in Theory.lean). */
 function turned(left,top){
  const names=scalars(top).filter(n=>left.some(p=>p.vars.get(n)?.poly&&p.vars.get(n).poly!==top.vars.get(n).poly)).slice(0,6);
  for(const n of names)for(const d of [1n,-1n]){
   const v=p=>scale(p.vars.get(n).poly,d),was=v(top);
   if(!left.every(p=>prove(p,shift(sub(was,v(p)),-1n))))continue;
   const facts=[1n,2n,4n].map(c=>shift(was,c)),after=c=>left.map(p=>{const q=fork(p);know(q,scale(c,-1n));return q}).filter(feasible);
   // Late enough for something else to fall, if there is such a time.
   for(const c of facts){const rest=after(c);if(rest.length&&!steps_.some(m=>rest.some(p=>prove(p,shift(sub(m(top),m(p)),-1n)))))continue;return {left:rest,by:{...c,until:true}}}
  }
  return null;
 }
 let steps_=[];
 function descends(s,top,begin,end,known,tell=()=>{}){
  if(!end.length){tell([]);return true}
  const used=[];
  if(s.decreases){
   const ms=s.decreases.map(e=>p=>plainly(e)?value(e,fork(p),blank())??fresh():fresh());
   const ok=end.every(p=>falls(p,ms.map(m=>[m(top),m(p)])));
   if(ok)tell(ms.map(m=>m(top)));
   return ok;
  }
  const at=e=>p=>value(e,fork(p),blank())??constant(0n),basic=[];
  const tests=(e,leave=false)=>{
   if(e.k==='logic'){tests(e.a,leave);tests(e.b,leave);return}
   if(!unary(e.a)||!unary(e.b))return;
   const l=at(e.a),r=at(e.b),up=p=>sub(r(p),l(p)),down=p=>sub(l(p),r(p));
   const op=leave?inverse[e.op]:e.op;
   if(op[0]==='<'||op==='!=')basic.push(up);
   if(op[0]==='>'||op==='!=')basic.push(down);
  };
  if(s.e)tests(s.e);
  // A test that ends the loop from inside bounds a quantity as well.
  (function exits(body){for(const x of body)if(x.k==='if'){
   if(basic.length<12&&(leaves(x.yes)||leaves(x.no)))tests(x.e,leaves(x.yes));
   exits(x.yes);exits(x.no);
  }})(s.body);
  const sums=basic.flatMap((a,i)=>basic.slice(i+1).map(b=>p=>add(a(p),b(p))));
  const stacks=s.k==='while'?gauge(s).filter(g=>g.count&&g(top)):[];
  const measures=[...basic,...stacks,...sums,...known].map(m=>({m,was:m(top)}))
   .filter(({m,was})=>!isConst(was)&&begin.every(p=>prove(p,shift(was,1n))));
  let left=end,phases=0;steps_=measures.map(m=>m.m);
  while(left.length){
   let best=null,by=null;
   for(const {m,was} of measures){
    const drop=left.map(p=>sub(was,m(p)));
    if(!left.every((p,i)=>prove(p,drop[i])))continue;
    const rest=left.filter((p,i)=>!prove(p,shift(drop[i],-1n)));
    if(rest.length<left.length&&(!best||rest.length<best.length)){best=rest;by=was}
    if(best?.length===0)break;
   }
   if(!best){
    const next=phases++<2&&turned(left,top);if(!next)return false;
    left=next.left;used.push(next.by);continue;
   }
   left=best;used.push(by);
  }
  tell(used);
  return true;
 }
 /* While a loop looks for what holds in every trip, a part that always returns has no say: no
    trip comes after it. A long one is left out until the facts are settled. */
 let brisk=false,skipped=false;const back=new WeakMap();
 function returns(stmts){
  let r=back.get(stmts);if(r!==undefined)return r;
  const ends=b=>{const s=b.at(-1);return !!s&&(s.k==='return'||s.k==='if'&&ends(s.yes)&&ends(s.no)||s.k==='match'&&s.arms.every(a=>ends(a.body)))};
  const loops=b=>b.some(s=>['while','for','forever'].includes(s.k)||s.k==='if'&&(loops(s.yes)||loops(s.no)));
  r=ends(stmts)&&loops(stmts);back.set(stmts,r);return r;
 }
 // At the end no more elements may be left than at the start. Its own calls count on that.
 const waning=t=>t.name+' '+t.op+' '+t.c,wane=(p,log,s)=>{for(const t of marked)if(!fn.unwaned?.includes(waning(t))){const d=p.open?.get(t)&&sub(first.open.get(t),p.open.get(t));mark('wanes',t,!!d&&prove(p,d),log);if(pace)mark('less',spot_(t,s),!!d&&prove(p,shift(d,-1n)),log)}},spot_=(t,s)=>{t.at??=new Map();if(!t.at.has(s))t.at.set(s,{});return t.at.get(s)};
 const returns_=(x,out=[])=>{if(x&&typeof x==='object'){if(x.k==='return')out.push(x);for(const v of Object.values(x))if(v&&typeof v==='object')returns_(v,out)}return out};
 function run(stmts,paths,log){
  if(!paths.length)return paths;
  if(brisk&&!pace&&returns(stmts)){skipped=true;return []}
  const names=new Set(paths[0].vars.keys()),was=near,sets=ahead(stmts);
  for(const [i,s] of stmts.entries()){
   near=sets[i];paths=live(paths);
   if(!paths.length)break;
   if(s.parallel)throw new GiveUp();
   spend(1);ran.add(s);
   // What a call may put into an array of this function.
   if(measuring)for(const i of s.e?.changes||[]){const q=output(s.e.name)?.params[i];if(!q?.keeps)for(const p of paths)span(p.vars.get(s.e.args[i].name)?.from,p,q?.cells?describe(p,fresh(),{lo:q.cells.domain[0],hi:q.cells.domain[1]}):null)}
   switch(s.k){
    case 'let':case 'var':for(const p of paths){
     const v=value(s.e,p,log);if(!s.counts)span(spot(s),p,v);fits(p,{...s,type:'int'},v,s,log);p.vars.set(s.name,{poly:v??fresh(),p:s.k==='var'?{...s,type:'int'}:undefined,from:s.counts?undefined:spot(s)});
    }break;
    case 'set':{
     // best = max(best, x) in a loop: either best is the larger one or x is.
     const pick=depth&&s.e.k==='call'&&(s.e.name==='max'||s.e.name==='min')&&s.e.args.some(a=>a.k==='name'&&a.name===s.name),which=new Map();
     if(pick&&paths.length<=limits.paths/2){
      const [a,b]=s.e.args,test={k:'binary',op:s.e.name==='max'?'>=':'<=',a,b,line:s.line};
      paths=paths.flatMap(p=>[true,false].flatMap(yes=>{const out=assume(test,yes?fork(p):p,yes,log);for(const q of out)which.set(q,yes?a:b);return out}));
     }
     for(const p of paths){
     const v=value(which.get(p)||s.e,p,log)??fresh(),old=p.vars.get(s.name);if(!old?.poly)throw new GiveUp();
     span(old.from,p,v);if(old.p)fits(p,old.p,v,s,log);
     p.vars.set(s.name,{...old,poly:v});
    }}break;
    case 'unpack':for(const p of paths){
     const results=value(s.e,p,log);
     s.names.forEach((name,i)=>p.vars.set(name,{poly:Array.isArray(results)?results[i]:fresh()}));
    }break;
    case 'array':for(const p of paths){const v=value(s.e,p,log);if(!s.blank)span(spot(s),p,v);
     if(watched.has(s.name)){forget(p,s.name);p.open??=new Map();for(const t of tallies)if(t.name===s.name&&t.sum)count_(p,t,v?scale(v,t.size):fresh());else if(t.name===s.name){const all=v&&passes(p,t,v);count_(p,t,all===null||!v?fresh():constant(all?t.size:0n))}}
     if(sorts.length){renew(p,s.name);p.owed=p.owed?.filter(f=>f.a!==s.name);if(sorted.has(s.name)&&v)p.whole=new Map(p.whole).set(s.name,v)}
     if(taken.includes(s.name)&&v&&s.exact===1)(p.reads??=new Map()).set(s.name+' 0 ',v);
     for(const k of spots_.get(s.name)||[])vague(p,s.name,k,v);
     p.vars.set(s.name,{len:constant(BigInt(s.exact)),cells:s.cells?.domain,from:spot(s)})}break;
    case 'put':{const all=[];for(const p of paths){
     const x=value(s.e,p,log),i=watched.has(s.name)&&value(s.at.index,p,blank());span(p.vars.get(s.name)?.from,p,x);const old=value(s.at,p,log);
     if(watched.has(s.name)){
      const low=least_.get(s.name);if(low!==undefined)mark('cells',s.name,!!x&&prove(p,shift(x,-low)),log);
      // An element that falls to 0 was above 0 before, or it was not. Both are looked at.
      let qs=[p];for(const t of tallies)if(t.drains&&t.name===s.name&&i&&x&&old)qs=qs.flatMap(q=>[old,x].reduce((l,v)=>l.flatMap(q=>{
       const d=t.op==='>'?shift(v,-t.c-1n):shift(scale(v,-1n),t.c-1n);if(passes(q,t,v)!==null)return [q];
       const a=fork(q);know(a,d);know(q,shift(scale(d,-1n),-1n));return [a,q].filter(feasible)}),[q]));
      for(const q of qs){
       if(sorted.has(s.name))settled(q,s.name,i,old,x);
       swap(q,s.name,i&&s.name+' '+i.c+' '+terms(i),i?old:null,x,log);
      }
      if(sorts.length)for(const q of qs)renew(q,s.name);
      all.push(...qs);continue;
     }
     if(sorts.length)renew(p,s.name);all.push(p);
    }paths=all}break;
    case 'print':if(s.e)for(const p of paths)value(s.e,p,log);break;
    case 'assert':for(const p of paths)mark('holds',s,claim(s.e,p)||!assume(s.e,fork(p),false,blank()).length,log);
     paths=paths.flatMap(p=>assume(s.e,p,true,log));break;
    case 'return':for(const p of paths){
     // A record comes field by field, or whole from a call to this same function.
     const whole=fn.fields&&s.e.k!=='record'?value(s.e,p,log):null;
     const parts=fn.fields?whole?fn.fields.map((_,i)=>Array.isArray(whole)?whole[i]:fresh()):s.e.args.map(x=>value(x,p,log)):null;
     if(parts&&!whole)parts.forEach((v,i)=>fits(p,fn.fields[i],v,s.e.args[i],log));
     const v=parts?null:value(s.e,p,log);
     if(p.dead)continue;
     if(pacts.length)kept_pacts(p,v,log);
     wane(p,log,s);
     if(!parts)span('return',p,v);
     mark('never',s,false,log);
     if(!parts)fits(p,fn,v,s,log);
     for(const a of fn.assertions||[])if(!a.sum){
      const q=fork(p);if(parts)parts.forEach((v,i)=>q.vars.set('result.'+fn.fields[i].name,{poly:v??fresh()}));else q.vars.set('result',{poly:v??fresh()});
      const ok=claim(a.e,q);
      mark('holds',a,ok,log);
     }
    }paths=[];break;
    case 'if':{
     const yes=[],no=[];
     for(const p of paths){yes.push(...assume(s.e,fork(p),true,log));no.push(...assume(s.e,p,false,log))}
     paths=keep([...run(s.yes,yes,log),...run(s.no,no,log)],new Set([...names,...paths[0].vars.keys()]));break;
    }
    case 'match':{
     const out=[],scope=new Set(paths[0].vars.keys());
     // Without a way to fail, only the ok arm can run, and it gets the value itself.
     const sure=function sure(e){return e.k==='num'||e.k==='name'||e.k==='binary'&&['+','-','*'].includes(e.op)&&sure(e.a)&&sure(e.b)}(s.e);
     for(const p of paths){const got=value(s.e,p,log);for(const a of s.arms)if(!sure||a.tag==='Ok'){const q=fork(p);if(a.tag==='Ok')q.vars.set(a.name,{poly:sure?got:fresh()});out.push(...run(a.body,[q],log))}}
     paths=keep(out,scope);break;
    }
    case 'while':case 'for':case 'forever':paths=loop(s,join(paths,constants)[0],log);break;
    default:throw new GiveUp();
   }
   if(paths.length>limits.paths/2&&tallies.some(t=>t.stack))paths=alike(paths);
   if(paths.length>limits.paths)paths=join(paths,constants);
  }
  near=was;return keep(live(paths),names);
 }
 let first=null;
 /* No run gets to a statement that no path reached. So nothing in it can go wrong, and the
    ordinary checks, which look at one place at a time, need not understand why. */
 let still=null;
 const asleep=e=>{
  if(!still){still=new Set();const all=x=>{if(!x||typeof x!=='object'||still.has(x))return;still.add(x);for(const y of Object.values(x))if(y&&typeof y==='object')all(y)};
   const look=stmts=>{for(const s of stmts){if(!ran.has(s)){all(s);continue}for(const k of ['body','yes','no'])if(Array.isArray(s[k]))look(s[k]);for(const a of s.arms||[])look(a.body)}};look(body)}
  return still.has(e);
 };
 const result={safe:e=>marks.safe.get(e)===true||!marks.safe.has(e)&&asleep(e),fits:e=>marks.fits.get(e)===true||!marks.fits.has(e)&&asleep(e),room:e=>marks.room.get(e)===true||!marks.room.has(e)&&asleep(e),stops:s=>marks.stops.get(s)===true||!ran.has(s),holds:a=>marks.holds.get(a)===true,idle:s=>!ran.has(s)};
 // never: no path that is possible for some input reaches a return.
 Object.assign(result,{never:()=>![...marks.never.values()].includes(false),calls:()=>![...marks.calls.values()].includes(false),empty:false,why,
  measured:written=>{try{return measured(written)}catch(e){if(e instanceof GiveUp)return written?{bad:null}:null;throw e}}});
 const none={safe:()=>false,fits:()=>false,room:()=>false,stops:()=>false,holds:()=>false,idle:()=>false,never:()=>false,calls:()=>false,measured:written=>written?{bad:null}:null,empty:false,why:new Map()};
 if(fn.mode==='forever'&&!fn.hinted)return none;
 try{
  const path={vars:new Map(),facts:[],models:[{v:new Map(),n:0,mine:true}]};
  for(const p of fn.params){
   const d=decl(p);
   if(d.t==='int')path.vars.set(p.name,{poly:describe(path,fresh(),d)});
   else{
    const len=d.exact?constant(BigInt(d.exact)):describe(path,fresh(),{lo:0n,hi:d.cap});
    path.vars.set(p.name,{len,text:d.t.startsWith('text'),cells:d.cells,input:!p.changed});
   }
  }
  for(const c of serials.values())path.vars.set(c,{poly:constant(0n)});
  if(mine.length>1&&mine.length<=5)mine.forEach((e,i)=>{for(const p of fn.params)if(path.vars.get(p.name).poly)path.vars.set(given_(i,p),{poly:constant(0n)})});
  const outside=[...marked,...tallies.filter(t=>(t.sum||t.outer)&&fn.params.some(p=>p.name===t.name))];
  if(outside.length){path.open=new Map();for(const t of outside)count_(path,t,fresh())}
  for(const p of fn.params)for(const k of spots_.get(p.name)||[])vague(path,p.name,k);
  // This function may count on what it asks for.
  for(const j of pacts){
   const at=n=>path.vars.get(fn.params[n].name);
   if(j.how==='new'){const v=describe(path,fresh(),{lo:0n,hi:j.cap});(path.reads??=new Map()).set(fn.params[j.from].name+' 0 ',v);j.L=v}else j.L=j.how==='cell'?counter(path,j.of,j):at(j.from).poly;
   j.x=asks_(j.kind,i=>at(i).poly,i=>at(i).len,k=>path.open.get(tallies.find(t=>!t.sum&&t.name===fn.params[k.at].name&&t.op===k.op&&t.c===k.c)),path);
   if(j.pre&&j.x)know(path,sub(scale(shift(scale(j.L,-1n),j.cap),over_(j)),j.x));
   // The element that this call is about is not marked: v < c, or another test that is a range.
   if(j.pre&&j.kind.here!==undefined){
    const {op,c}=j.kind,p=fn.params[j.kind.at],key=place_(p.name,at(j.kind.here).poly),old=path.reads?.get(key),v=old||fresh(),[lo,hi]=p.cells?.domain||[];if(!old)describe(path,v,{lo,hi});(path.reads??=new Map()).set(key,v);
    if(op==='=='||op==='<'||op==='<='||op==='!='&&hi===c)know(path,shift(scale(v,-1n),op==='<'||op==='!='?c-1n:c));
    if(op==='=='||op==='>'||op==='>='||op==='!='&&lo===c)know(path,shift(v,-(op==='>'||op==='!='?c+1n:c)));
   }
  }
  first=fork(path);
  const start=[...fn.requires,...fn.begun||[]].reduce((ps,s)=>ps.flatMap(p=>assume(s.e,p,true,blank())),[path]);
  result.empty=!start.length;
  for(const p of run(body,start,marks))if(!p.dead)wane(p,marks,'end');
  if([...marks.wanes.values()].includes(false)){const old=fn.unwaned;fn.unwaned=[...old||[],...[...marks.wanes].filter(([,ok])=>!ok).map(([t])=>waning(t))];try{return analyze(fn,body,decl,output)}finally{fn.unwaned=old}}
  if([...marks.pacts.values()].includes(false)){const old=fn.unpacted;fn.unpacted=[...old||[],...[...marks.pacts].filter(([,ok])=>!ok).map(([k])=>k)];try{return analyze(fn,body,decl,output)}finally{fn.unpacted=old}}
  result.pacts=pacts.map(({L,x,...j})=>({...j,of_:j.how==='cell'?j.from:fn.params.findIndex(p=>p.name===j.list)}));
  // Some element may be below the limit after all. So once more without it.
  if(least_.size&&[...marks.cells.values()].includes(false)){const old=fn.unfloored;fn.unfloored=[...old||[],...[...marks.cells].filter(([,ok])=>!ok).map(([n])=>n)];try{return analyze(fn,body,decl,output)}finally{fn.unfloored=old}}
  result.work=work;result.sites=marks.sites;result.first=first;
  if(pace){
   const calls=marks.sites.map(s=>({vars:new Map(),facts:s.facts,to:{vars:new Map(fn.params.map((p,i)=>[p.name,s.args[i]])),open:s.open}})),scalar=fn.params.filter(p=>first.vars.get(p.name).poly).map(p=>p.name);
   const get=(n,q)=>q.vars.get(n)?.poly??fresh(),tried=f=>{work=0;try{return f()}catch(e){if(!(e instanceof GiveUp))throw e;return null}};
   // What falls with every call of the function to itself, and how fast. As in hurry.
   result.depth=()=>tried(()=>{
    const list=[...scalar.flatMap(n=>[q=>get(n,q),q=>scale(get(n,q),-1n)]),...scalar.length>8?[]:scalar.flatMap((a,i)=>scalar.flatMap((b,j)=>i===j?[]:[...i<j?[q=>add(get(a,q),get(b,q))]:[],q=>sub(get(a,q),get(b,q))])),
     // A counter that goes up to the length of an array that every call hands on.
     ...scalar.length>8?[]:fn.params.filter(p=>first.vars.get(p.name).len&&!isConst(first.vars.get(p.name).len)).slice(0,3).flatMap(p=>[q=>q.vars.get(p.name)?.len??fresh(),...scalar.flatMap(n=>[q=>sub(q.vars.get(p.name)?.len??fresh(),get(n,q)),q=>add(q.vars.get(p.name)?.len??fresh(),get(n,q))])])],out=[];
    // Each call finds fewer elements without a mark. A run may only mark, and never the other way round.
    // From which statement on has every run that gets there marked an element?
    const from_=t=>{const ok=s=>marks.less.get(spot_(t,s))!==false;if(!ok('end'))return null;let i=body.length;while(i&&returns_(body[i-1]).every(ok))i--;return i};
    for(const t of marked)if(calls.every(p=>p.to.open?.get(t)&&prove(p,shift(sub(first.open.get(t),p.to.open.get(t)),-1n))))out.push({kind:'step',m:{c:t.size,t:[]},d:1n,each:null,marks:t.name,once:marks.lifts.get(t)!==false,from:from_(t)});
    if(marked.length&&!out.length&&!begun_)for(const f of again_()?.depth?.()||[])if(f.marks)out.push({...f,once:f.once&&[...marks.lifts.values()].every(Boolean),m:{c:f.m.c+1n,t:[]}});
    for(const g of list){
     const was=g(first),k0=[-1n,0n,1n,2n].find(k=>calls.every(p=>prove(p,shift(was,k-1n))));if(k0===undefined)continue;
     const m=shift(was,k0),now=calls.map(p=>shift(g(p.to),k0)),text=render(m,first);if(!text)continue;
     if(!calls.every((p,i)=>prove(p,shift(sub(m,now[i]),-1n))))continue;
     const k=[2n,3n,4n].find(k=>calls.every((p,i)=>prove(p,sub(scale(m,k-1n),scale(now[i],k)))));
     // What is never above k and falls by 1 always loses a part of 1/k. That says nothing about how it shrinks.
     if(k&&!prove(first,shift(scale(m,-1n),k)))out.push({kind:'shrink',m:text,k});
     let d=1n;for(const c of constants)if(c>d&&calls.every((p,i)=>prove(p,shift(sub(m,now[i]),-c))))d=c;
     // How much lower is it in each of the calls that the function makes?
     const each=new Map();if(marks.sites.every(s=>s.vars))for(const s of marks.sites){const now=g({vars:new Map(fn.params.map((v,i)=>[v.name,s.args[i]]))}),p={vars:new Map(),facts:s.facts};let c=1n;while(c<6n&&prove(p,shift(sub(g(first),now),-c-1n)))c++;each.set(s.at,each.has(s.at)&&each.get(s.at)<c?each.get(s.at):c)}
     out.push({kind:'step',m:text,d,each:circled?null:[...each.values()]});
    }
    return out;
   })||[];
   /* How do the calls of one run divide x, or x - y, between them? A run counts what is above 0.
        sum    all of them together get at most x
        less   and at least 1 is left over in every run that makes a call
        half   all of them together get at most x / 2
        part   each of them gets at most (k-1)/k of x
        some   a run that makes a call has at least 1 */
   result.divide=(x,y)=>tried(()=>{
    if(!marks.sites.every(s=>s.vars))return null;
    // A call in a loop is made more than once, so what one run hands out is not known.
    const lone=!circled&&mine.length<=5;
    const of=q=>y?sub(get(x,q),get(y,q)):get(x,q),was=of(first),arg=(s,j)=>{const g=n=>s.vars.get(given_(j,{name:n}))?.poly||fresh();return y?sub(g(x),g(y)):g(x)};
    const p=s=>({vars:new Map(),facts:s.facts}),now=marks.sites.map(s=>of({vars:new Map(fn.params.map((v,i)=>[v.name,s.args[i]]))}));
    // This call with every choice of the earlier ones.
    const all=(f)=>marks.sites.every((s,i)=>{const others=mine.map((_,j)=>j).filter(j=>j!==s.at),q=p(s);
     for(let c=0;c<1<<others.length;c++){let t=now[i];others.forEach((j,b)=>{if(c>>b&1)t=add(t,arg(s,j))});if(!f(q,t))return false}return true});
    const sum=lone&&all((q,t)=>prove(q,sub(was,t))),part_=[2n,3n,4n].find(k=>marks.sites.every((s,i)=>prove(p(s),sub(scale(was,k-1n),scale(now[i],k))))),part=part_&&prove(first,shift(scale(was,-1n),part_))?undefined:part_;
    // Where no call gets more than 0, none of this matters: such a run is a last one.
    return {sum,circled,some:marks.sites.every(s=>prove(p(s),shift(was,-1n))),less:sum&&all((q,t)=>prove(q,shift(sub(was,t),-1n))),half:sum&&all((q,t)=>prove(q,sub(was,scale(t,2n)))),part};
   });
   // Parameters whose size no call raises above the size of some parameters of the first call.
   result.steady=()=>tried(()=>{
    const from=new Map(),zero=constant(0n);
    for(const n of scalar){const xs=new Set([n]),list=[null,n,...scalar],at=b=>b?get(b,first):zero;
     // Between two of them, or between one and zero, it is no larger than the larger one.
     if(calls.every(p=>{const x=get(n,p.to),top=list.find(b=>prove(p,sub(at(b),x))),low=list.find(b=>prove(p,sub(x,at(b))));for(const b of [top,low])if(b)xs.add(b);return top!==undefined&&low!==undefined}))from.set(n,xs)}
    for(let more=true;more;){more=false;for(const [n,xs] of [...from])for(const x of [...xs]){if(!from.has(x)){from.delete(n);more=true;break}for(const y of from.get(x))if(!xs.has(y)){xs.add(y);more=true}}}
    return from;
   })||new Map();
  }

  if(pace)for(const [s,x] of marks.pace)pace.set(s,entered.has(s)?{...x,entered:true}:x);
  result.step=[!!fn.brief,!!fn.shares,work];return result;
 }catch(e){
  if(!(e instanceof GiveUp))throw e;
  spans?.clear();
  // Out of effort. Once more without the guesses about running totals, which cost the most.
  if(!fn.brief)try{fn.brief=true;const r=analyze(fn,body,decl,output);r.work=(r.work||0)+work;return r}finally{fn.brief=false}
  // Three loops inside each other can need more. The whole analysis then gets four times as much, once.
  // In a long function the guesses about totals would take that as well, so it goes on without them.
  if(!fn.probe&&!fn.risk&&!((fn.effort||0)>=600000)){const old=fn.effort;fn.effort=old?600000:4*limits.work;fn.brief=!!fn.only||loops_(body)>3;try{const r=analyze(fn,body,decl,output);r.work=(r.work||0)+work;return r}finally{fn.effort=old;fn.brief=true}}
  if(!fn.probe&&!fn.shares&&!pace){fn.shares=limits.work/2;const old=fn.effort;fn.effort=Math.max(old||0,8*limits.work);try{const r=analyze(fn,body,decl,output);r.work=(r.work||0)+work;return r}finally{fn.effort=old;delete fn.shares}}
  return {...none,work,step:[true,true,work]};
 }
}
/* What does this function promise about its own result? Guesses come from its
   stopping cases and parameters. All of them are assumed of its own calls, and
   each one that a return does not then prove is dropped, until all remain.
   known: what was proved about the same function before, with wider ranges. Only that is
   tried then, and it is proved again. Returns what is left, and its analysis. */
function promises(fn,body,decl,output,self,known){
 const none={left:[],last:null};
 if(fn.fields||fn.type!=='int'||known&&!known.length)return none;
 const all=(x,f)=>Array.isArray(x)?x.some(y=>all(y,f)):!!x&&typeof x==='object'&&(f(x)||Object.values(x).some(y=>all(y,f)));
 const from=new Set(),own=e=>all(e,x=>x.k==='call'&&x.name===fn.name||x.k==='name'&&from.has(x.name));
 for(let n=-1;n<from.size;){n=from.size;all(body,s=>{if(['let','var','set'].includes(s.k)&&own(s.e))from.add(s.name);return false})}
 const list=fn.gives&&!fn.gives.exact;
 if(!list&&!all(body,x=>x.k==='call'&&x.name===fn.name&&x.args.some(own)))return none;
 const ints=new Set(fn.params.filter(p=>decl(p).t==='int').map(p=>p.name)),num=v=>({k:'num',v});
 const plain=e=>e.k==='num'||e.k==='name'&&ints.has(e.name)||e.k==='binary'&&'+-*'.includes(e.op)&&plain(e.a)&&plain(e.b);
 const edges=[];all(body,s=>{if(s.k==='return'&&plain(s.e))edges.push(s.e);return false});
 for(const name of ints)edges.push({k:'name',name});
 // The result of a function that returns a list stands for its length: as long as an argument, as two of them, or one off.
 if(list){
  const line=fn.line,add=(op,a,b)=>({k:'binary',op,a,b,line}),lens=fn.params.filter(p=>p.type!=='int'&&!p.out).slice(0,4).map(p=>({k:'call',name:'len',line,args:[{k:'name',name:p.name,line}]}));
  edges.unshift(...lens,...lens.flatMap((a,i)=>lens.slice(i+1).map(b=>add('+',a,b))),...lens.slice(0,2).flatMap(a=>[add('+',a,num(1n)),add('-',a,num(1n))]));
 }
 edges.push(num(0n),num(1n));
 let left=edges.slice(0,12).flatMap(b=>['>=','<='].map(op=>({k:'ensure',line:fn.line,e:{k:'binary',op,a:{k:'name',name:'result'},b}})));
 if(known)left=known.map(s=>({...s,line:fn.line}));
 const said=self.assertions,cell=fn.probe?.cell||[],over={probe:undefined,requires:fn.requires.filter(s=>s.line!==0&&!cell.includes(s.e))},whole=assertions=>{const own={...over,assertions};return new Proxy(fn,{get:(f,k)=>k in own?own[k]:f[k],set:(f,k,v)=>{own[k]=v;return true},deleteProperty:(f,k)=>{own[k]=undefined;return true}})};
 let last=null;
 try{
  while(left.length){
   self.assertions=[...said,...left];
   const r=analyze(whole([...fn.assertions||[],...left]),body,decl,output),kept=left.filter(r.holds);
   if(kept.length===left.length){last=r;break}
   left=kept;
  }
 }finally{self.assertions=said}
 // The last round looked at the whole function with exactly these facts, so that is the analysis of the function too.
 return {left,last:cell.length||fn.probe?null:last};
}
return {analyze,promises,infeasible,rooms,lists:lists_,counter:counter_};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Relations;
