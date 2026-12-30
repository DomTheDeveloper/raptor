/* Loops where nobody can prove yet whether they end, or this compiler cannot. That is not
   the same as knowing nothing. For each such loop this file finds out:
   - what a run costs, counted in trips, whatever their number is,
   - for which remainders of the input the number surely falls below where it began, so that
     the least input without an end can only have one of the others,
   - that every input up to a limit ends, by running it, or which inputs come back to a
     number they had before and so never end,
   - whether it is a known open problem of mathematics.
   What is proved, what was only run, and what is only expected is said each time. */
const Frontier=(()=>{
'use strict';
const node=typeof module!=='undefined'&&module.exports;
const Known=node?require('./theory.js'):Theory,Machine=()=>node?require('./vm.js'):ExactVM;
const inverse=new Set(['<','<=','>','>=','==','!=']);
const every=(x,f)=>{if(Array.isArray(x))x.forEach(y=>every(y,f));else if(x&&typeof x==='object'&&!(x instanceof Map)){f(x);Object.values(x).forEach(y=>every(y,f))}};
const writes=(b,out=new Set())=>{every(b,x=>{if(['set','put'].includes(x.k))out.add(x.name);for(const i of x.changes||[])out.add(x.args[i].name)});return out};
/* The loop in question, and what its number starts as. A function that ends with calls of
   itself is a loop over its input. */
function place(f,line){
 let at=-1;for(const [i,s] of f.body.entries())if(['while','forever'].includes(s.k)&&!s.parallel&&(line===undefined||(s.self||s.line)===line))at=i;
 if(at>=0){
  const start=new Map(f.params.map(p=>[p.name,p.type==='int'?p.name:null]));let plain=true;
  for(const s of f.body.slice(0,at)){if(['let','var','set'].includes(s.k))start.set(s.name,s.e.k==='name'?start.get(s.e.name)??null:s.e.k==='num'?s.e.v:null);else plain=false}
  return {s:f.body[at],at,start,plain};
 }
 let again=false,other=false;every(f.body,x=>{if(x.k==='recur')again=true;if(x.k==='call'&&x.name===f.name)other=true;if(['while','for','forever'].includes(x.k))other=true});
 // return f(...) at the end of a run is the same as another trip.
 const tail=b=>b.map(s=>s.k==='return'&&s.e.k==='call'&&s.e.name===f.name?{k:'recur',e:s.e,line:s.line}:s.k==='if'?{...s,yes:tail(s.yes),no:tail(s.no)}:s);
 const body=tail(f.body);other=false;every(body,x=>{if(x.k==='call'&&x.name===f.name&&!body_of(body,x))other=true;if(['while','for','forever'].includes(x.k))other=true;if(x.k==='recur')again=true});
 if(!again||other)return null;
 return {s:{k:'recur',body,line:f.line},recur:true,start:new Map(f.params.map(p=>[p.name,p.name])),plain:true};
}
const body_of=(b,call)=>{let y=false;every(b,x=>{if(x.k==='recur'&&x.e===call)y=true});return y};
const Unset=Symbol();   // a number that nothing is known about
/* One trip in fast numbers. NaN stands for too large, and null for the end. */
function fast(s,x){
 const names=new Map([[x,0]]),slot=n=>{if(!names.has(n))names.set(n,names.size);return names.get(n)},M=Number.MAX_SAFE_INTEGER;
 const E=e=>{
  if(e.k==='num'){const v=Number(e.v);return ()=>v}if(e.k==='name'){const i=slot(e.name);return i?R=>{const v=R[i];if(v===undefined)throw Unset;return v}:R=>R[i]}
  if(e.k!=='binary'||inverse.has(e.op))return ()=>NaN;const a=E(e.a),b=E(e.b);
  switch(e.op){case '+':return R=>a(R)+b(R);case '-':return R=>a(R)-b(R);case '*':return R=>a(R)*b(R);case '%':return R=>a(R)%b(R);case '/':return R=>{const u=a(R),v=b(R);return (u-u%v)/v}}
  return ()=>NaN;
 };
 const T=e=>{if(e.k==='logic'){const a=T(e.a),b=T(e.b);return e.op==='and'?R=>a(R)&&b(R):R=>a(R)||b(R)}const a=E(e.a),b=E(e.b);return {'<':R=>a(R)<b(R),'<=':R=>a(R)<=b(R),'>':R=>a(R)>b(R),'>=':R=>a(R)>=b(R),'==':R=>a(R)===b(R),'!=':R=>a(R)!==b(R)}[e.op]};
 // Only what the number needs. The rest cannot change where it goes.
 const needs=new Set([x]),look=e=>every(e,y=>{if(y.k==='name')needs.add(y.name)});if(s.e)look(s.e);
 for(let n=-1;n!==needs.size;){n=needs.size;every(s.body,y=>{if(y.k==='if')look(y.e);if(['let','var','set'].includes(y.k)&&needs.has(y.name))look(y.e);if(y.k==='recur')look(y.e.args[s.at])})}
 const B=b=>{const list=[];for(const y of b){
  if(['let','var','set'].includes(y.k)){if(!needs.has(y.name))continue;const i=slot(y.name),e=E(y.e);list.push(R=>{const v=e(R);if(!(v<=M&&v>=-M))return 3;R[i]=v;return 0})}
  else if(y.k==='if'){const t=T(y.e),a=B(y.yes),c=B(y.no);list.push(R=>t(R)?a(R):c(R))}
  else if(y.k==='return')list.push(()=>1);
  else if(y.k==='recur'){const e=E(y.e.args[s.at]);list.push(R=>{const v=e(R);if(!(v<=M&&v>=-M))return 3;R[0]=v;return 2})}
 }return R=>{for(let i=0;i<list.length;i++){const r=list[i](R);if(r)return r}return 0}};
 const go=s.e?T(s.e):()=>true,body=B(s.body),R=[];
 return v=>{R.length=1;R[0]=v;if(!go(R))return null;const r=body(R);return r===1?null:r===3?NaN:R[0]};
}
/* Every x from 0 to `to`: does it end? A run that falls below its start goes on as a run
   that was looked at before. Inputs from 'low' up count. Smaller numbers are only numbers
   that a run may come to: 'dead' says that one of them never ends, or is not known to, and
   'zero' that a run can come to 0. */
function scan(s,x,A,{to=1000000,trips=3000,open=5,time=2500,low=0}={}){
 const step=fast(s,x),known=new Int32Array(to+1),out={to:0,low,dead:false,zero:false,longest:null,rounds:[],open:[],total:0,ended:0},end=Date.now()+time,homes=new Map(),lost=n=>{if(n<low)out.dead=true};
 const round_=(n,round)=>{homes.set(n,round);lost(n);if(n>=low&&!out.rounds.some(r=>r.round[0]===round[0]))out.rounds.push({n,round})};
 // -1: never ends. -2: not known.
 for(let n=0;n<=to;n++){
  if(!(n&1023)&&Date.now()>end)break;
  let v=n,j=0,big=null;const from=n;
  if(n&&!out.zero){let z;try{z=step(n)}catch(e){if(e===Unset)return null;throw e}if(z===0)out.zero=true}
  for(;;){try{v=step(v)}catch(e){if(e===Unset)return null;throw e}if(v===null||v<n&&v>=0)break;j++;if(v!==v||v<0){big=true;break}if(v===from||j>trips){big=true;break}}
  if(v!==null&&!big)j++;
  if(big){   // from the start in exact numbers, with an eye on numbers that come back
   let a=BigInt(n);j=0;const seen=new Map();let done=false;
   for(;j<trips;j++){
    if(seen.has(a)){known[n]=-1;const list=[...seen.keys()].slice(seen.get(a)),least=list.reduce((x,y)=>x<y?x:y),i=list.indexOf(least),round=[...list.slice(i),...list.slice(0,i)];round_(n,round);done=true;break}
    seen.set(a,j);a=A.next(a);if(a===undefined)return null;if(a===null){v=null;done='end';break}
    if(a<0n)break;if(a<BigInt(n)){v=Number(a);j++;done='end';break}
   }
   if(done===true){out.to=n;continue}
   if(!done){known[n]=-2;lost(n);if(n>=low)out.open.push({n,trips:j,digits:a.toString(2).length});out.to=n;if(out.open.length>=open)break;continue}
  }
  const k=v===null?0:known[v];if(k<0){known[n]=k;lost(n);if(k===-1)round_(n,homes.get(v));out.to=n;continue}
  known[n]=j+k;out.to=n;if(n<low)continue;out.total+=j+k;out.ended++;if(!out.longest||j+k>out.longest.trips)out.longest={n,trips:j+k};
 }
 return out;
}
// The same way for each remainder of 2 as in the 3n + 1 problem, for all numbers from some one on.
function collatz(A){
 const same=(r,j,a,b)=>{const f=A.follow(2n,r,j,1n);return f&&f.last?f.last[0]===a&&f.last[1]===b:f?.kind==='falls'&&f.a===a&&f.b===b};
 return same(0n,1,1n,0n)&&(same(1n,1,6n,4n)||same(1n,1,3n,2n));
}
/* A loop that goes from k to k + d until something is true for k. */
function search(f,P){
 const {s}=P;if(P.recur||s.k!=='while')return null;
 const steps=s.body.filter(y=>y.k==='set'&&y.e.k==='binary'&&y.e.op==='+'&&y.e.a.k==='name'&&y.e.a.name===y.name&&y.e.b.k==='num'&&y.e.b.v>0n);
 const used=new Set();every(s.e,e=>{if(e.k==='name')used.add(e.name)});
 const k=steps.find(y=>used.has(y.name)&&[...writes(s.body)].every(n=>n===y.name||!used.has(n))&&s.body.filter(z=>z.k==='set'&&z.name===y.name).length===1);
 if(!k||s.body.some(y=>y.k==='if'&&(()=>{let r=false;every(y,z=>{if(z.k==='return'||z.k==='set'&&z.name===k.name)r=true});return r})()))return null;
 return {k:k.name,d:k.e.b.v};
}
const lists=[
 {is:[2,3,5,7,11,13,17,19,23,29],what:'the prime numbers',proved:'There are infinitely many (Euclid), and one between n and 2n for every n >= 1 (Bertrand and Chebyshev).'},
 {is:[3,5,11,17,29,41,59,71,101,107],what:'the first numbers of the twin primes',open:'Nobody knows whether there are infinitely many. That is the twin prime conjecture.'},
 {is:[2,3,5,11,23,29,41,53,83,89],what:'the Sophie Germain primes, where 2p + 1 is prime too',open:'Nobody knows whether there are infinitely many.'},
 {is:[6,28,496,8128],what:'the perfect numbers',open:'Nobody knows whether there are infinitely many, or whether an odd one exists.'},
 {is:[1,2,4,6,10,14,16,20,24,26],what:'the numbers n where n^2 + 1 is prime',open:'Nobody knows whether there are infinitely many. That is one of Landau\'s problems.'},
 {is:[2,3,5,7,13,17,19,31],what:'the numbers p where 2^p - 1 is prime (Mersenne)',open:'Nobody knows whether there are infinitely many.'},
 {is:[3,5,17,257,65537],what:'the Fermat primes',open:'Nobody knows whether there is a sixth one.'},
];
/* From n = 0 on: the first number that ends the loop. */
function found(f,fns,P,L,{time=4000,trips=400000,upto=10000n}={}){
 if(P.start.get(L.k)===null||typeof P.start.get(L.k)==='bigint'&&f.params.length||!P.plain||f.params.length>1)return null;
 const g={...f,body:[...f.body.slice(0,P.at),{...P.s},{k:'return',line:f.line,e:{k:'name',name:L.k}}]},V=Machine(),end=Date.now()+time,all=fns.slice(0,fns.indexOf(f)),out={values:[],to:-1,gap:0n,at:null,open:null};
 const run=args=>{let t=0;const r=V.execute([...all,g],args,{trip:()=>++t>trips||(t&255)===0&&Date.now()>end,writeLine:()=>{},writeInt:()=>true,readByte:()=>-1});return r.ok?BigInt(r.value??r.result):null};
 if(!f.params.length){const v=run([]);return {...out,none:v===null,one:v}}
 for(let n=0n;n<=upto&&Date.now()<end;){
  let v;try{v=run([n])}catch{return null}
  if(v===null){out.open=n;break}
  if(v<n)return null;out.values.push(v);if(v-n>out.gap){out.gap=v-n;out.at=n}
  // Every start between n and v, in steps of d, ends at v as well.
  if(L.d===1n){out.to=Number(v);n=v+1n}else{out.to=Number(n);n++}
 }
 return out;
}
/* What is known about a function without a limit. trips is what a run costs in trips. */
function look(f,{fns=[f],line,to,time}={}){
 const P=place(f,line);if(!P)return null;const out={line:P.recur?f.line:P.s.self||P.s.line,recur:!!P.recur};
 if(P.recur){P.s.x=null}
 const L=search(f,P);
 let calls=false;every(P.s.e||[],e=>{if(e.k==='call')calls=true});
 if(L&&calls){
  const r=found(f,fns,P,L,{time});out.kind='search';out.k=L.k;out.step=L.d;if(!r)return out;
  const v=[...new Set(r.values.map(Number))],known=v.length>=4&&lists.find(l=>{const n=Math.min(l.is.length,v.length);const at=l.is.indexOf(v[0]);return at>=0&&at<2&&n>=4&&v.slice(0,n-at).every((x,i)=>x===l.is[i+at])});
  return {...out,found:{to:r.to,first:v.slice(0,8),gap:r.gap,at:r.at,open:r.open,none:!!r.none,one:r.one},known:known||null};
 }
 // The function as a loop over one of its inputs, each class of numbers settled.
 for(const [x,i] of P.recur?f.params.map((p,i)=>[p.name,i]):[[null]]){
  const s=P.recur?{...P.s,x,at:i}:P.s,r=Known.settle(s);if(!r||!r.floor&&!r.wild)continue;const from=P.start.get(r.x);
  return {...out,kind:'decided',x:r.x,from:typeof from==='bigint'?null:from,linear:r.linear,K:r.K,C:r.C,stay:r.stay.map(c=>({M:c.M,r:c.r,q:c.q0,side:c.side})),rounds:r.rounds};
 }
 const names=P.recur?f.params.map((p,i)=>[p.name,i]):[...writes(P.s.body)].map(n=>[n]);
 for(const [x,i] of names){
  const s=P.recur?{...P.s,x,at:i}:P.s,d=Known.driven(s);if(!d)return null;
  const B=d.B,depth=Math.max(2,Math.floor(16/Math.log2(Number(B)))),c=Known.classes(s,x,B,{nodes:60000,limit:B**BigInt(depth)});if(!c)continue;
  const from=P.start.get(x),floor=f.params.find(p=>p.name===from)?.floor,low=floor>0n&&floor<1000n?Number(floor):0,r=scan(s,x,c.A,{to,time,low});if(!r)continue;
  // Can a run from a large input come to a small number that never ends? Not to 0, if no first step did up to `to` and all constants are small.
  let small=true;every(s,e=>{if(e.k==='num'&&(e.v>999n||e.v<-999n))small=false});r.safe=!r.dead||low===1&&!r.zero&&small&&r.to>=100000;
  return {...out,kind:'remainders',x,from:typeof from==='bigint'?null:from,start:typeof from==='bigint'?from:undefined,base:B,M:c.M,left:c.left?.length??null,some:(c.left||[]).slice().sort((a,b)=>a<b?-1:1).slice(0,5),exact:c.q,within:c.J,
   factor:c.trips?2**(c.drift/c.trips):null,scan:r,collatz:collatz(c.A)};
 }
 return null;
}
const n_=x=>Number(x).toLocaleString('en-US'),share=x=>{const p=100*x;return (p>=99.95?p.toFixed(3):p.toFixed(1)).replace(/\.0+$/,'')+'%'};
/* The numbers from which nothing ends, class by class: x % 6 is 0, 2 or 4, from 2 up. */
function decided(r){
 const v=r.from||r.x,out=[],or=xs=>xs.length>1?xs.slice(0,-1).join(', ')+' or '+xs.at(-1):String(xs[0]),groups=new Map();
 // All classes for the largest M, and then as few as there can be.
 for(const side of [1n,-1n]){
  const cs=r.stay.filter(c=>c.side===side);if(!cs.length)continue;let M=cs.reduce((m,c)=>c.M>m?c.M:m,1n),set=new Map();
  for(const c of cs)for(let k=c.r;k<M;k+=c.M){const from=c.M*c.q+c.r;set.set(k,from)}
  for(let d=1n;d<M;d++)if(M%d===0n&&[...set].every(([k])=>{for(let i=k%d;i<M;i+=d)if(!set.has(i))return false;return true})){const m=new Map();for(const [k,q] of set){const i=k%d;if(!m.has(i)||m.get(i)>q)m.set(i,q)}set=m;M=d;break}
  const least=[...set].map(([k,q])=>{let n=q;for(let i=q-M;i>=0n&&cs.some(c=>i%c.M===c.r&&i>=c.M*c.q+c.r);i-=M)n=i;return n}).reduce((a,b)=>a<b?a:b),rs=[...set.keys()].sort((a,b)=>a<b?-1:1);
  const reach=side>0n?'from '+least+' up':'from '+(least?'-':'')+least+' down';
  out.push(M===1n?'any number '+reach:(M===2n?(rs[0]?'an odd number ':'an even number '):'a number '+reach+' whose '+(side<0n?'size':'value')+' leaves '+or(rs)+' when divided by '+M)+(M===2n?reach:''));
 }
 const rounds=r.rounds.slice(0,6).map(l=>l.length>8?l.slice(0,6).join(', ')+', ... ('+l.length+' numbers)':l.length>1?l.join(', '):String(l[0]));
 const lines=[['proved','Every '+v+' is decided, by following whole classes of remainders. A run that ends takes at most '+(r.K?r.K+(r.linear?' * '+r.x:' * digits('+r.x+')')+' + ':'')+r.C+' trips.']];
 if(out.length)lines.push(['proved','It never ends once '+r.x+' is '+out.join(', or ')+': '+r.x+' comes back to the same remainder and is no smaller then.']);
 if(rounds.length)lines.push(['proved','It goes round for ever at '+rounds.join('; at ')+(r.rounds.length>6?'; and '+(r.rounds.length-6)+' more':'')+'.']);
 return lines;
}
/* In words: [what it is worth, the sentence]. */
function say(r){
 const out=[],v=r.from||r.x;
 if(r.kind==='search'){
  const F=r.found;out.push(['known','The loop on line '+r.line+' looks for the first '+r.k+' that passes its test. It ends exactly if there is one.']);
  if(F?.none)out.push(['run','None was found in the time it had.']);
  if(F?.first?.length)out.push(['run','Every start from 0 to '+n_(F.to)+' finds one. The first are '+F.first.join(', ')+(F.at!==null?'. The longest way is from '+n_(F.at)+' to '+n_(BigInt(F.at)+F.gap):'')+'.']);
  if(F?.open!=null)out.push(['run','From '+F.open+' none was found in the time it had.']);
  if(r.known)out.push([r.known.open?'open':'known','These look like '+r.known.what+'. '+(r.known.open||r.known.proved)]);
  return out;
 }
 if(r.kind==='decided')return decided(r);
 const s=r.scan;
 if(r.collatz)out.push(['open','This is the 3n + 1 problem of Collatz (1937). Nobody knows whether it ends for every '+v+'. Others have run every number below 2^71 (Barina 2025), and all of them end.']);
 else out.push(['open','Loops that divide and multiply by remainders have no general method: Conway proved in 1972 that none can decide them all.']);
 if(r.left!==null){
  const M=Number(r.M),clear=s.safe&&!s.rounds.length&&!s.open.length&&BigInt(s.to)>=r.exact;
  if(r.left<M)out.push(['proved',share(1-r.left/M)+' of all '+v+(r.exact>0n&&!clear?' from '+n_(r.exact)+' up':'')+' fall below where they begin, or end, within '+r.within+' trips. The least '+v+' without an end, if there is one,'+(clear?' is above '+n_(s.to)+' and':r.exact>0n?' is below '+n_(r.exact)+' or':'')+' has one of '+n_(r.left)+' of the '+n_(M)+' remainders of '+v+' % '+n_(M)+': '+r.some.join(', ')+(r.left>r.some.length?' and so on':'')+'.']);
 }
 for(const c of s.rounds.slice(0,3))out.push(['proved',v+' = '+n_(c.n)+' never ends. It comes to '+(c.round.length>8?c.round.slice(0,6).join(', ')+', ... and after '+c.round.length+' trips ':c.round.join(', ')+', and then ')+'to '+c.round[0]+' again.']);
 if(s.longest)out.push(['run',(s.rounds.length||s.open.length?n_(s.ended)+' of the '+n_(s.to-s.low+1)+' numbers':'Every '+v)+' from '+n_(s.low)+' to '+n_(s.to)+(s.rounds.length||s.open.length?' end':' ends')+'. The longest run is '+n_(s.longest.n)+', with '+n_(s.longest.trips)+' trips'+(s.ended?', and the average is '+n_(Math.round(s.total/s.ended)):'')+'.']);
 for(const o of s.open.slice(0,2))out.push(['run',v+' = '+n_(o.n)+' was followed for '+n_(o.trips)+' trips and then had '+n_(o.digits)+' binary digits.']);
 if(r.factor!==null&&Math.abs(r.factor-1)>.005)out.push(['expected','On average a trip multiplies '+r.x+' by '+r.factor.toFixed(3)+(r.factor<1?', so runs should end.':', so most runs should grow without an end.')+' That is what one would expect, and no proof.']);
 return out;
}
/* Is every input decided, although no short formula says which of them end? */
function sure(f){
 let more=0;every(f.body,x=>{if(['while','for','forever'].includes(x.k)||x.k==='call'&&x.name!==f.name)more++});const P=place(f);if(!P||more>(P.recur?0:1))return null;
 for(const [x,at] of P.recur?f.params.map((p,i)=>[p.name,i]):[[null]]){const r=Known.settle(P.recur?{...P.s,x,at}:P.s);if(r&&(r.floor||r.wild))return r}
 return null;
}
return {sure,look,say,place,scan,fast};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Frontier;
