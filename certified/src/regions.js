/* Predict which inputs halt for programs with any number of integer inputs, and for
   functions that call themselves more than once. Then prove it for all integers.

   A cell is a set of states x = c0 + c1*p1 + c2*p2 + ... where each p is any integer
   ("free") or any whole number from 0. When a test would treat two states of a cell
   differently, the cell is split into smaller cells of the same form, so the arithmetic
   stays exact. A free p is only split when a test needs it. A test on a sum of many
   inputs makes the sum itself the new p, so it takes two cells however many there are.

   The guess is a tree of questions about the variables at each loop head, such as
   "x - y >= 1" or "x + y is even", learned from the states that small inputs visit.
   The proof covers every part of the tree that a run can reach.
     never   every state leads to a state of a part that is said to never halt
     halts   within a few trips each state returns or makes a rank smaller. A rank is
             one quantity with a floor, or two in order. It cannot fall forever.
   When a proof fails, states from the failing cell are run and the tree is learned
   again. A wrong guess fails the proof, so it can do no harm.

   A program may also read a stream. Each read_byte() can give any byte, the end of the file
   or an error, and there is no last read. Two questions are asked, each with two answers:
     every   every stream halts, or some stream runs forever
     some    some stream halts, or no stream halts
   A claim about every stream follows all answers of each read. A claim about some stream
   has to name an answer that works. */
const Regions=(()=>{
'use strict';
const limits={side:12,far:true,trips:120,near:60,samples:1200,rounds:14,work:260000,unroll:[4,12],leaves:40,live:64,big:1e9,only:null};   // only: the tests let the guesser hear just these answers
const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},mod=(a,m)=>((a%m)+m)%m;
class Stop{constructor(why){this.why=why}}      // no prediction
class Fork{constructor(parts){this.parts=parts}} // how to split the cell
const comparisons=['==','!=','<','<=','>','>='];

// ---- The function as a flat list of steps
function flatten(f){
 const reads=!!f.externalIO;
 if(!f.params.length&&!reads||f.params.some(p=>p.type!=='int')||reads&&f.skeleton||f.usesFinite||f.maybe||f.failures?.length)return null;
 const code=[],num=v=>({k:'num',v}),bin=(op,a,b)=>({k:'binary',op,a,b});
 const names=(e,out=new Set())=>{if(e.k==='name')out.add(e.name);for(const x of [e.a,e.b,...(e.args||[])])if(x)names(x,out);return out};
 const fine=e=>e.k==='num'||e.k==='name'||(e.k==='binary'&&['+','-','*','/','%',...comparisons].includes(e.op)||e.k==='logic')&&fine(e.a)&&fine(e.b)||e.k==='call'&&['min','max'].includes(e.name)&&e.args.length===2&&e.args.every(fine);
 let ok=true;const use=e=>{if(!e||!fine(e))ok=false;return e};
 // The compiler writes f(..) + f(..) as a free choice of one call. Both calls are made.
 const choice=e=>e.k==='binary'&&e.op==='=='&&e.a.k==='any';
 const block=body=>{for(const s of body){
  if(!ok)return;
  if(s.k==='let'||s.k==='var'||s.k==='set')code.push({op:'set',name:s.name,e:use(s.e)});
  else if(s.k==='return')code.push({op:'end',how:'halts'});
  else if(s.k==='print'){if(s.e)use(s.e)}
  else if(s.k==='if'){
   if(reads&&choice(s.e)){ok=false;return}
   const t=choice(s.e)?{op:'choice'}:{op:'test',e:use(s.e)};code.push(t);block(s.yes);
   if(s.no?.length){const g={op:'go'};code.push(g);t.no=code.length;block(s.no);g.to=code.length}else t.no=code.length;
  }else if(s.k==='while'){
   const at=code.length,t={op:'test',e:use(s.e)};code.push({op:'head'},t);block(s.body);code.push({op:'go',to:at});t.no=code.length;
  }else if(s.k==='match'&&s.e.k==='call'&&s.e.name==='read_byte'){
   const t={op:'read',ways:[]},outs=[];code.push(t);
   for(const a of s.arms){
    const byte=a.tag==='Ok';if(!byte&&!['EndOfFileError','ReadError'].includes(a.tag)){ok=false;return}
    t.ways.push({to:code.length,byte,name:byte?a.name:null,tag:a.tag});block(a.body);const g={op:'go'};code.push(g);outs.push(g);
   }
   for(const g of outs)g.to=code.length;
  }else ok=false;
 }};
 const asks=[];
 for(const p of f.params){
  const me={k:'name',name:p.name};
  for(const v of [p.floor,p.domain?.[0]])if(v!==undefined)asks.push(bin('>=',me,num(v)));
  for(const v of [p.ceiling,p.domain?.[1]])if(v!==undefined)asks.push(bin('<=',me,num(v)));
  if(p.nonzero)asks.push(bin('!=',me,num(0n)));
 }
 for(const s of f.requires)asks.push(s.e);
 const outs=asks.map(e=>{const t={op:'test',e:use(e)};code.push(t);return t});
 if(reads)code.push({op:'head'});   // so that nothing is read before the first head
 block(f.body);for(const t of outs)t.no=code.length;
 code.push({op:'end',how:'out'});
 if(!ok)return null;
 const inputs=f.params.map(p=>p.name),live=code.map(()=>new Set());
 for(let again=true;again;){again=false;for(let i=code.length-1;i>=0;i--){
  const c=code[i],s=live[i],n=s.size,add=xs=>xs.forEach(x=>s.add(x));
  if(c.op==='set'){for(const x of live[i+1])if(x!==c.name)s.add(x);if(live[i+1].has(c.name))add(names(c.e))}
  else if(c.op==='go')add(live[c.to]);else if(c.op==='read')for(const w of c.ways)add([...live[w.to]].filter(x=>x!==w.name));else if(c.op!=='end'){add(live[i+1]);if(c.no!==undefined){if(c.e)add(names(c.e));add(live[c.no])}}
  if(s.size!==n)again=true;
 }}
 // Bytes to try: those that the program mentions and their neighbours.
 const bytes=new Set([0,1,65]);
 if(reads){const scan=e=>{if(!e)return;if(e.k==='num'){const v=Number(e.v);for(const x of [v,v-1,v+1])if(x>=0&&x<256)bytes.add(x)}for(const x of [e.a,e.b,...(e.args||[])])scan(x)};for(const c of code)scan(c.e)}
 return {code,live:live.map(s=>[...s]),inputs,reads,bytes:[...bytes].slice(0,16)};
}

// ---- Exact affine arithmetic. A line is [c0,c1,...] with one entry per parameter.
const flat=l=>{for(let i=1;i<l.length;i++)if(l[i])return false;return true};
const plus=(a,b,k=1n)=>a.map((x,i)=>x+k*b[i]),times=(a,k)=>a.map(x=>x*k),fixed=(v,like)=>like.map((_,i)=>i?0n:v);
let free=[];   // which entries of the current cell are free
const spare=l=>{let k=0;for(let i=1;i<l.length;i++)if(l[i]&&free[i]&&(!k||abs(l[i])<abs(l[k])))k=i;return k};
const zero=i=>Object.assign(l=>l.filter((_,j)=>j!==i),{drop:i});
/* Entry i divides all others of line l, so l = l0 + c*u with u free. Use u in place of pi,
   as it is, from t upwards (u = t + p) or below t (u = t - 1 - p). */
const swap=(l,i,t,s)=>Object.assign(m=>{
 if(!m[i])return m;const c=l[i],k=m[i]*(c<0n?-1n:1n),r=m.map((x,j)=>j===i?0n:j?x-m[i]*(l[j]/c):x);
 r[i]=s<0?-k:k;r[0]+=s?k*(s<0?t-1n:t):0n;return r;
},s?{whole:i}:{});
const uneven=(l,i)=>{for(let j=1;j<l.length;j++)if(l[j]%l[i])return j;return 0};
const next=i=>l=>l[i]?l.map((x,j)=>j?x:x+l[i]):l;
const over=(i,j)=>l=>l[i]?l.map((x,k)=>k===j?x+l[i]:x):l;                          // pi = pj + pi'
const under=(i,j)=>l=>l[j]?l.map((x,k)=>k===i||!k?x+l[j]:x):l;                      // pj = pi + 1 + pj'
const every=(i,q,r)=>l=>l[i]?l.map((x,k)=>k===i?x*q:k?x:x+r*l[i]):l;                // pi = q*pi' + r
/* Is the line at least 0 on the whole cell? Split where the answer changes. */
function atLeast(l){
 const k=spare(l);
 if(k){
  const j=uneven(l,k),c=abs(l[k]);if(!j){const t=-((l[0]-mod(l[0],c))/c);throw new Fork([swap(l,k,t,1),swap(l,k,t,-1)])}
  const q=c/gcd(c,l[j]);if(q>64n)throw new Stop('large factor');throw new Fork(Array.from({length:Number(q)},(_,r)=>every(j,q,BigInt(r))));
 }
 let up=0,down=0;for(let i=1;i<l.length;i++){if(l[i]>0n&&(!up||l[i]>l[up]))up=i;if(l[i]<0n&&(!down||l[i]<l[down]))down=i}
 if(!down&&l[0]>=0n)return true;if(!up&&l[0]<0n)return false;
 if(up&&down)throw new Fork([over(up,down),under(up,down)]);
 const i=up||down;if(abs(l[0])>400n*abs(l[i]))throw new Stop('large constant');
 throw new Fork([zero(i),next(i)]);
}
const less=l=>l.map((x,i)=>i?x:x-1n);
const sign=l=>flat(l)?(l[0]>0n?1:l[0]<0n?-1:0):!atLeast(l)?-1:atLeast(less(l))?1:0;
const same=l=>flat(l)?l[0]===0n:atLeast(l)&&!atLeast(less(l));
function remainder(l,m){   // from 0 to m-1, the same on the whole cell
 if(l.reduce((n,x,i)=>n+(i&&x%m?1:0),0)>1){const k=spare(l);if(k&&!uneven(l,k))throw new Fork([swap(l,k,0n,0)])}
 for(let i=1;i<l.length;i++)if(l[i]%m){const q=m/gcd(m,l[i]);if(q>64n)throw new Stop('large divisor');throw new Fork(Array.from({length:Number(q)},(_,r)=>every(i,q,BigInt(r))))}
 return mod(l[0],m);
}
function line(e,env,like){
 if(e.k==='num')return fixed(BigInt(e.v),like);if(e.k==='name')return env.get(e.name);
 if(e.k==='logic'){const a=line(e.a,env,like);return same(a)===(e.op==='and')?a:line(e.b,env,like)}
 const a=line(e.a||e.args[0],env,like),b=line(e.b||e.args[1],env,like);
 if(e.k==='call')return atLeast(plus(b,a,-1n))===(e.name==='min')?a:b;
 switch(e.op){
  case '+':return plus(a,b);case '-':return plus(a,b,-1n);
  case '*':if(flat(a))return times(b,a[0]);if(flat(b))return times(a,b[0]);throw new Stop('product');
  case '/':case '%':{
   if(!flat(b)||b[0]===0n)throw new Stop('divisor');
   const m=abs(b[0]);let r=remainder(a,m);if(r&&!atLeast(a))r-=m;
   return e.op==='%'?fixed(r,like):plus(a,fixed(r,like),-1n).map(x=>x/b[0]);
  }
 }
 const d=plus(a,b,-1n),t=e.op==='=='?same(d):e.op==='!='?!same(d):e.op==='>='?atLeast(d):e.op==='<'?!atLeast(d):e.op==='<='?atLeast(times(d,-1n)):!atLeast(times(d,-1n));
 return fixed(t?1n:0n,like);
}

// ---- Fast runs of single states, with the graph of what leads to what
class Big{}
function runner({code,live,inputs,bytes},spend,some){
 const slots=new Map(),slot=n=>{if(!slots.has(n))slots.set(n,slots.size);return slots.get(n)};
 const guard=v=>{if(v>limits.big||v<-limits.big)throw new Big();return v+0};
 const make=e=>{
  if(e.k==='num'){const v=Number(e.v);return ()=>v}if(e.k==='name'){const i=slot(e.name);return s=>s[i]}
  const a=make(e.a||e.args[0]),b=make(e.b||e.args[1]);
  if(e.k==='logic')return e.op==='and'?s=>a(s)&&b(s):s=>a(s)||b(s);
  if(e.k==='call')return e.name==='min'?s=>Math.min(a(s),b(s)):s=>Math.max(a(s),b(s));
  return {'+':s=>guard(a(s)+b(s)),'-':s=>guard(a(s)-b(s)),'*':s=>guard(a(s)*b(s)),'/':s=>{const d=b(s);if(!d)throw new Big();return Math.trunc(a(s)/d)+0},'%':s=>{const d=b(s);if(!d)throw new Big();return a(s)%d+0},
   '==':s=>+(a(s)===b(s)),'!=':s=>+(a(s)!==b(s)),'<':s=>+(a(s)<b(s)),'<=':s=>+(a(s)<=b(s)),'>':s=>+(a(s)>b(s)),'>=':s=>+(a(s)>=b(s))}[e.op];
 };
 inputs.forEach(slot);
 const steps=code.map(c=>({...c,f:c.e?make(c.e):null,i:c.op==='set'?slot(c.name):0,ways:c.ways?.flatMap(w=>w.byte?bytes.map(b=>({to:w.to,i:slot(w.name),b,say:b})):[{to:w.to,say:w.tag}]).filter(w=>!limits.only||limits.only.includes(w.say))}));
 const nodes=new Map(),dull=40,places=live.map(vs=>vs.map(slot));
 const node=(pc,vals)=>{const key=pc+'|'+vals.join();let n=nodes.get(key);if(!n)nodes.set(key,n={pc,vals,how:null,next:null});return n};
 // From just after `pc` to the next heads.
 function step(pc,s){
  for(;;){const c=steps[pc];
   if(c.op==='end')return {how:c.how};
   if(c.op==='head')return {next:[node(pc,places[pc].map(i=>s[i]))]};
   if(c.op==='read'){   // one step for each answer
    const next=[],by=[];let exit=null;spend(1);if(!c.ways.length)throw new Big();
    for(const w of c.ways){
     const t=[...s];if(w.b!==undefined)t[w.i]=w.b;const r=step(w.to,t);
     if(r.how||r.exit)exit??=[w.say,...(r.exit||[])];
     (r.next||[]).forEach((x,i)=>{if(!next.includes(x)){next.push(x);by.push([w.say,...(r.by?.[i]||[])])}});
     if(next.length>400)throw new Big();
    }
    return next.length?{next,by,exit}:{how:'halts',exit};
   }
   if(c.op==='choice'){const a=step(pc+1,[...s]),b=step(c.no,s),next=[...(a.next||[]),...(b.next||[])];return next.length?{next}:a}
   if(c.op==='set'){if(live[pc+1].includes(c.name))s[c.i]=c.f(s);pc++}else if(c.op==='test')pc=c.f(s)?pc+1:c.no;else pc=c.to;
  }
 }
 // 'halts', 'never' for a state that leads back to itself, or 'long'.
 function settle(root,trips){
  if(some)return reach(root,trips);
  if(root.how&&(root.how!=='long'||root.tried>=trips-1))return root.how;
  const stack=[[root,0]];root.busy=true;let count=0;
  const done=(n,how)=>{n.how=how;n.busy=false;n.height=how==='halts'?1+(n.next||[]).reduce((s,x)=>Math.max(s,x.height||0),0):0},
  // A long run hints at "never" only if its numbers keep growing.
  long=grows=>{
   const size=x=>x.vals.reduce((s,v)=>Math.max(s,Math.abs(v)),0),most=xs=>xs.reduce((s,[x])=>Math.max(s,size(x)),0),k=stack.length;
   grows??=k>8&&most(stack.slice(-Math.ceil(k/4)))>most(stack.slice(0,Math.ceil(k/2)));
   stack.forEach(([x],i)=>{done(x,'long');x.tried=k-i;x.grows=grows});return 'long';
  };
  while(stack.length){
   const top=stack.at(-1),n=top[0];
   if(!n.next&&!n.end){
    if(count%4===3)spend(Math.ceil(n.vals.length/4));
    if(++count>trips)return long();
    const s=[];places[n.pc].forEach((i,j)=>s[i]=n.vals[j]);
    try{const r=step(n.pc+1,s);n.by=r.by;n.exit=r.exit;if(r.how)n.end=r.how;else n.next=r.next}catch(e){if(!(e instanceof Big))throw e;return long(true)}
   }
   if(n.end){done(n,n.end);stack.pop();continue}
   if(top[1]===n.next.length){done(n,'halts');stack.pop();continue}
   const m=n.next[top[1]];
   if(m.busy||m.how==='never'){for(const [x] of stack)done(x,'never');return 'never'}
   if(m.how==='halts'){top[1]++;continue}
   if(m.how==='long'&&(trips<=limits.trips?m.grows||m.tried>=dull:m.tried>=trips-count))return long(m.grows);
   m.busy=true;stack.push([m,0]);
  }
  return root.how;
 }
 /* The same for "some stream halts": can a return be reached at all? Every second step
    tries the state with the smallest numbers, since most ways out are near 0. */
 function reach(root,trips){
  if(root.how&&(root.how!=='long'||root.tried>=trips))return root.how;
  const size=x=>x.vals.reduce((s,v)=>s+Math.abs(v),0),seen=new Map([[root,null]]),row=[root],wait=[];let at=0,low=0,found=null,cut=false;
  const take=x=>{const s=Math.min(size(x),500);(wait[s]??=[]).push(x);if(s<low)low=s},least=()=>{while(low<wait.length&&!wait[low]?.length)low++;return wait[low]?.pop()};
  const used=new Set(),pull=small=>{let n;do n=small?least():row[at++];while(n&&used.has(n));return n};
  take(root);
  for(let n;!found&&(n=pull(used.size%2));){   // nothing left means that every state was seen
   used.add(n);if(used.size%4===3)spend(1);
   if(n.how==='halts'){found=n;break}if(n.how==='never')continue;
   if(used.size>trips){cut=true;break}
   if(!n.next&&!n.end){
    const s=[];places[n.pc].forEach((i,j)=>s[i]=n.vals[j]);
    try{const r=step(n.pc+1,s);n.by=r.by;n.exit=r.exit;if(r.how)n.end=r.how;n.next=r.next||[];spend(1+(n.next.length>>2))}catch(e){if(!(e instanceof Big))throw e;cut=true;continue}
   }
   if(n.end||n.exit){n.how='halts';n.height=1;found=n;break}
   for(const x of n.next)if(!seen.has(x)){seen.set(x,n);row.push(x);take(x)}
  }
  if(found)for(let n=found,h=found.height;n;n=seen.get(n)){if(n.how!=='halts'){n.how='halts';n.height=++h}}
  else if(!cut)for(const n of seen.keys())n.how='never';
  else{
   root.how='long';root.tried=trips;root.grows=row.some(x=>size(x)>size(root)+3);
  }
  return root.how;
 }
 const begin=args=>{const s=[...args];try{return step(0,s)}catch(e){if(e instanceof Big)return {how:'long'};throw e}};
 return {node,settle,begin,nodes};
}

// The same made-up numbers each time.
const dice=seed=>()=>{seed=(seed*1103515245+12345)%2147483648;return Math.floor(seed/65536)/32768};
/* Some members of a cell: the corner, one step along each entry, then further away. */
function picks({like,free},most){
 const k=like.length-1,out=[Array(k).fill(0)],roll=dice(7),sizes=[1,3,3,9,25];
 for(let i=0;i<k&&i<5;i++)out.push(out[0].map((_,j)=>+(i===j)));
 while(out.length<most)out.push(out[0].map(()=>{const s=sizes[out.length%5];return roll()<.25?0:Math.floor(roll()*(s+1))}));
 return out.slice(0,most).map((p,i)=>p.map((x,j)=>BigInt(free[j+1]&&(i%2^roll()<.3)?-x:x)));
}
/* Small inputs to start from. With many inputs a plain random choice almost never makes
   all of them positive, or all zero but one, so some draws lean that way. */
function starts(n){
 const side=n===1?60:limits.side,line=Array.from({length:2*side+1},(_,i)=>(i%2?1:-1)*Math.ceil(i/2)+0),out=[];
 if(n<2)return n?line.map(a=>[a]):[[]];
 if(n===2){
  for(const a of line)for(const b of line)out.push([a,b]);
  if(limits.far)for(const a of [-37,-20,17,26,41])for(const b of [-33,-18,-2,0,1,3,19,29,40])out.push([a,b],[b,a]);
  return out;
 }
 const seen=new Set(),roll=dice(11),add=v=>{const k=v.join();if(!seen.has(k)){seen.add(k);out.push(v)}},int=s=>Math.floor(roll()*(2*s+1))-s+0,zeros=Array(n).fill(0),most=limits.far?800:side*side*4;
 add(zeros);for(let i=0;i<n;i++)for(const v of [1,-1,2,-3,side])add(zeros.map((_,j)=>i===j?v:0));
 for(let t=0;t<most*3&&out.length<most;t++){
  const s=[2,4,side,limits.far&&t%7===0?40:side][t%4],kind=Math.floor(t/4)%8,one=Math.floor(roll()*n),two=Math.floor(roll()*n);let v=zeros.map(()=>int(s));
  if(kind===1)v=v.map(Math.abs);if(kind===2)v=v.map(x=>-Math.abs(x)+0);if(kind===3)v=v.map((x,i)=>i===one?-Math.abs(x)+0:Math.abs(x));
  if(kind===4)v=v.map((x,i)=>i===one||i===two?x:0);if(kind===5)v=v.map((x,i)=>i===one?x:v[0]);
  if(kind===6)v[one]-=v.reduce((a,b)=>a+b,0);if(kind===7)v=v.map((x,i)=>i===one?x:Math.abs(x)+1);
  if(t%5===4){v.sort((a,b)=>a-b);if(t%3)[v[one],v[two]]=[v[two],v[one]]}
  add(v);
 }
 return out;
}

// ---- Learn a tree of questions from labelled states
const dot=(form,v)=>{let s=0;for(let i=0;i<form.length;i++)s+=form[i]*v[i];return s};
function learn(points,forms,mods){
 let leaves=0;
 const cost=(a,b)=>a&&b?-(a*Math.log2(a/(a+b))+b*Math.log2(b/(a+b))):0;
 const grow=(pts,depth)=>{
  let yes=0;for(const p of pts)yes+=p.y;
  if(!yes||yes===pts.length||depth>40){if(++leaves>limits.leaves+6*forms[0]?.length)throw new Stop('no pattern');return {how:yes*2>=pts.length&&yes?'halts':'never'}}
  let best=null;const all=cost(yes,pts.length-yes),offer=(score,q)=>{if(!best||score>best.score+1e-9)best={score,...q}};
  for(const [k,form] of forms.entries()){
   const weight=(form.own?1:form.reduce((s,x)=>s+Math.abs(x),0))*.6+k*.01,vals=pts.map(p=>dot(form,p.v)),order=[...pts.keys()].sort((i,j)=>vals[i]-vals[j]);
   for(let i=0,j;i<order.length;i=j){   // equal to one value
    const v=vals[order[i]];let ones=0;for(j=i;j<order.length&&vals[order[j]]===v;j++)ones+=pts[order[j]].y;
    if(j-i<pts.length&&Math.abs(v)<50)offer(all-cost(ones,j-i-ones)-cost(yes-ones,pts.length-(j-i)-yes+ones)-weight-1-Math.log2(1+Math.abs(v))*.4,{form,c:v,eq:true});
   }
   let a=0;
   for(let i=0;i+1<order.length;i++){
    a+=pts[order[i]].y;const lo=vals[order[i]],hi=vals[order[i+1]];if(lo===hi)continue;
    const n=i+1,c=lo<0&&hi>0?0:lo>=0?lo+1:hi;
    offer(all-cost(a,n-a)-cost(yes-a,pts.length-n-yes+a)-weight-Math.log2(1+Math.abs(c))*.4,{form,c});
   }
   for(const m of mods){
    const ones=new Array(m).fill(0),tot=new Array(m).fill(0);pts.forEach((p,i)=>{const r=((vals[i]%m)+m)%m;tot[r]++;ones[r]+=p.y});
    for(let r=0;r<m;r++)if(tot[r]&&tot[r]<pts.length)offer(all-cost(ones[r],tot[r]-ones[r])-cost(yes-ones[r],pts.length-tot[r]-yes+ones[r])-weight-1-m*.15,{form,m,r});
   }
  }
  if(!best)throw new Stop('no pattern');
  const {form,c,m,r,eq}=best,test=eq?p=>dot(form,p.v)===c:m?p=>((dot(form,p.v)%m)+m)%m===r:p=>dot(form,p.v)>=c,A=[],B=[];
  for(const p of pts)(test(p)?A:B).push(p);
  return {form,eq,big:form.map(BigInt),c:c===undefined?c:BigInt(c),m:m&&BigInt(m),r:m&&BigInt(r),yes:grow(A,depth+1),no:grow(B,depth+1)};
 };
 const t=grow(points,0);
 let id=0;const tag=(n,path)=>{if(n.how){n.id=id++;n.path=path}else{tag(n.yes,[...path,[n,true]]);tag(n.no,[...path,[n,false]])}};tag(t,[]);
 return t;
}
const ask=(q,v)=>{let s=0n;q.big.forEach((c,i)=>s+=c*v[i]);return q.m?mod(s,q.m)===q.r:q.eq?s===q.c:s>=q.c};
const find=(t,v)=>{while(!t.how)t=ask(t,v)?t.yes:t.no;return t};
const askLine=(q,ls)=>{let s=fixed(0n,ls[0]);q.big.forEach((c,i)=>{if(c)s=plus(s,ls[i],c)});return q.m?remainder(s,q.m)===q.r:q.eq?same(plus(s,fixed(q.c,s),-1n)):atLeast(plus(s,fixed(q.c,s),-1n))};
const findLine=(t,ls)=>{while(!t.how)t=askLine(t,ls)?t.yes:t.no;return t};

function formsFor(k,more=[]){
 const simple=k<=4;
 const out=[],unit=(...ps)=>{const f=new Array(k).fill(0);for(const [i,c] of ps)f[i]=c;return f};
 for(let i=0;i<k;i++)out.push(unit([i,1]));
 if(simple)for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)out.push(unit([i,1],[j,-1]),unit([i,1],[j,1]));
 if(k<=2)for(let i=0;i<k;i++)for(let j=0;j<k;j++)if(i!==j)out.push(unit([i,2],[j,-1]),unit([i,2],[j,1]),unit([i,3],[j,-1]));
 for(const f of more){const g=f.find(Boolean)<0?f.map(x=>-x||0):f;const same=out.find(o=>o.join()===g.join());if(!same)out.push(g);if(k>2)(same||g).own=true}
 return out;
}
/* Quantities that may fall. A `size` is a sum of absolute values, or with 'up' a sum of the
   values above zero. Neither is ever negative. */
function ranksFor(vars,more=[]){
 const out=[],k=vars.length,add=(forms,size)=>out.push({forms:forms.map(f=>f.map(BigInt)),plain:forms,size,vars}),n=f=>f.map(x=>-x||0);
 const unit=(...ps)=>{const f=new Array(k).fill(0);for(const [i,c] of ps)f[i]=c;return f};

 const single=()=>{for(let i=0;i<k;i++){add([unit([i,1])]);add([n(unit([i,1]))]);add([unit([i,1])],true)}};
 if(k<=6)single();
 const all=vars.map((_,i)=>unit([i,1]));   // everything together
 if(k>1){add(all,'up');add(all.map(n),'up');add([vars.map(()=>1)]);add(all,true)}
 if(k>6)single();
 if(k<=6)for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){
  const d=unit([i,1],[j,-1]),s=unit([i,1],[j,1]);
  add([s]);add([d]);add([n(d)]);add([n(s)]);add([d],true);add([s],true);add([unit([i,1]),unit([j,1])],true);
  for(const [p,q] of [[1,2],[2,1],[-1,2],[2,-1],[1,-2],[-2,1],[-1,-2],[-2,-1],[1,3],[3,1]])add([unit([i,p],[j,q])]);
 }
 for(const f of more)if(f.filter(Boolean).length>1){add([f]);add([n(f)]);add([f],true)}
 return out;
}
const amount=(r,n,vars)=>{let t=0;for(const f of r.plain){let s=0;for(let i=0;i<f.length;i++)if(f[i])s+=f[i]*n.vals[vars.indexOf(r.vars[i])];t+=r.size==='up'?Math.max(0,s):r.size?Math.abs(s):s}return t};
const amountLine=(r,env,like)=>{let t=fixed(0n,like);for(const f of r.forms){let s=fixed(0n,like);f.forEach((c,i)=>{if(c)s=plus(s,env.get(r.vars[i]),c)});if(r.size&&!atLeast(s))s=times(s,r.size==='up'?0n:-1n);t=plus(t,s)}return t};

/* How much smaller the quantity is now than at the start. Parts that did not change cancel,
   so their signs do not matter. */
function lost(r,start,env,like){
 const part=(f,e)=>{let s=fixed(0n,like);f.forEach((c,i)=>{if(c)s=plus(s,e.get(r.vars[i]),c)});return s};
 const was=r.forms.map(f=>part(f,start)),now=r.forms.map(f=>part(f,env));
 for(let i=was.length-1;i>=0;i--){const j=now.findIndex(l=>l.every((x,k)=>x===was[i][k]));if(j>=0){was.splice(i,1);now.splice(j,1)}}
 const size=l=>r.size&&!atLeast(l)?times(l,r.size==='up'?0n:-1n):l;
 return now.reduce((t,l)=>plus(t,size(l),-1n),was.reduce((t,l)=>plus(t,size(l)),fixed(0n,like)));
}

function predict(f,note=()=>{},question='every'){
 try{return search(f,note,question)}catch(e){if(e instanceof Stop)return note(e.why),null;throw e}
}
function search(f,note,question){
 const some=question==='some';
 const flatCode=flatten(f);if(!flatCode)return note('not this kind of program'),null;
 const {code,live,inputs,reads,bytes}=flatCode;let work=0;
 let proved=false;   // single answers after the proof are not counted
 const spend=n=>{if(!proved&&(work+=n)>limits.work*Math.max(1,Math.min(2,inputs.length/3)))throw new Stop('out of work')};
 const heads=code.map((c,i)=>c.op==='head'?i:-1).filter(i=>i>=0);
 if(heads.some(h=>live[h].length>limits.live))return note('too many variables'),null;
 const R=runner(flatCode,k=>spend(k),some),n=inputs.length;
 // Numbers in the program suggest remainders.
 const literals=new Set();const scan=e=>{if(!e)return;if(e.k==='num'){const v=Math.abs(Number(e.v));if(v>1&&v<=12)literals.add(v)}for(const x of [e.a,e.b,...(e.args||[])])scan(x)};
 for(const c of code)scan(c.e);
 // Two steps in one trip add up, so their sum and difference count too.
 const small=[1,...literals].filter(x=>x<=12),mixed=literals.size>4?[]:small.flatMap(x=>small.flatMap(y=>[x+y,x-y])).filter(x=>x>1&&x<=12);
 const mods=[...new Set([2,3,4,...mixed,...literals,...[...literals].filter(x=>x<=6).map(x=>2*x)])].filter(m=>n<7||literals.has(m)).sort((a,b)=>a-b);
 // Sums that the program itself compares, such as y - a + b, written in the variables at
 // some point before. From each head this looks one trip ahead, from the inputs two.
 const linear=(e,env)=>{
  if(e.k==='num')return new Map();if(e.k==='name')return env.get(e.name)||null;if(e.k!=='binary')return null;
  const a=linear(e.a,env),b=linear(e.b,env),scale=(m,k)=>new Map([...m].map(([n,v])=>[n,v*k]));if(!a||!b)return null;
  if(e.op==='+'||e.op==='-'){const o=new Map(a);for(const [k,v] of b)o.set(k,(o.get(k)||0)+(e.op==='+'?v:-v));return o}
  if(e.op==='*'&&e.a.k==='num')return scale(b,Number(e.a.v));if(e.op==='*'&&e.b.k==='num')return scale(a,Number(e.b.v));
  return null;
 };
 const traced=new Map();
 const own=(at,vars)=>{
  if(traced.has(at))return traced.get(at);
  const out=new Map(),add=l=>{
   if(!l)return;let f=vars.map(v=>l.get(v)||0);const g=f.reduce((a,b)=>{b=Math.abs(b);while(b)[a,b]=[b,a%b];return a},0);
   if(!g)return;f=f.map(x=>x/g+0);if(f.every(x=>Math.abs(x)<=20)&&!out.has(f.join())&&!out.has(f.map(x=>-x+0).join()))out.set(f.join(),f);
  },look=(e,env)=>{if(e.k==='logic'){look(e.a,env);look(e.b,env)}else if(e.k==='binary'){if(comparisons.includes(e.op))add(linear({k:'binary',op:'-',a:e.a,b:e.b},env));look(e.a,env);look(e.b,env);if(e.op==='%')add(linear(e.a,env))}};
  let row=[[at,new Map(vars.map(v=>[v,new Map([[v,1]])])),at<0?2:1]],steps=0;
  while(row.length&&steps<600&&out.size<(n>2?16:4)){   // nearest first
   const later=[];
   for(let [pc,env,left] of row)for(pc=at===pc?at+1:pc;steps++<600;){
    const c=code[pc];if(c.op==='end')break;
    if(c.op==='head'){for(const v of live[pc])add(env.get(v));if(--left<0)break;later.push([pc+1,env,left]);break}
    if(c.op==='set'){look(c.e,env);env=new Map(env).set(c.name,linear(c.e,env));pc++}
    else if(c.op==='go')pc=c.to;
    else if(c.op==='read'){for(const w of c.ways)later.push([w.to,w.name?new Map(env).set(w.name,null):env,left]);break}
    else{if(c.e)look(c.e,env);later.push([c.no,env,left]);pc++}
   }
   row=later;
  }
  const list=[...out.values()].slice(0,n>2?24:6);traced.set(at,list);return list;
 };
 // Labelled states for each head, from small inputs and from failed proofs.
 const known=new Map(heads.map(h=>[h,new Map()]));
 // A long run says little if its numbers are so large that counting down could take as long.
 const near=(v,trips=limits.near*2)=>v.every(x=>Math.abs(x)*Math.max(2,v.length*(v.length>2?1.5:1))<=trips);
 const keep=(node,deep)=>{let row=[node];for(let i=0;i<deep&&row.length;i++){const more=[];for(const x of row){if(some&&!x.how)R.settle(x,limits.trips);const m=known.get(x.pc),key=x.vals.join();if(m.has(key))continue;if(x.how&&x.how!=='out')m.set(key,x);if(x.next)more.push(...x.next)}row=reads?more.slice(0,60):more}};
 const roots=starts(n);
 // With a stream there are many ways on from each state, so take the small inputs first and stop in time.
 if(reads&&n>1){const size=v=>v.reduce((s,x)=>s+Math.abs(x),0);roots.sort((a,b)=>size(a)-size(b))}
 let vain=0;
 for(const a of roots){
  if(reads&&work>limits.work*.3)break;
  const r=R.begin(a);for(const x of r.next||[]){const how=R.settle(x,vain>20?limits.trips>>2:limits.trips);if(some)vain=how==='halts'?0:vain+1;keep(x,reads?4:8)}
 }
 const sampleOf=h=>{
  let list=[...known.get(h).values()].filter(x=>x.how!=='long'||x.grows&&(x.must?live[h].length<3||near(x.vals,3000):near(x.vals)));
  if(list.length>limits.samples){const must=list.filter(x=>x.must),rest=list.filter(x=>!x.must),k=Math.ceil(rest.length/limits.samples);list=[...must,...rest.filter((_,i)=>i%k===0)]}
  return list;
 };
 let trees=new Map(),leavesOf=new Map();
 const relearn=h=>{
  const list=sampleOf(h).map(x=>({v:x.vals,y:x.how==='halts'?1:0}));spend(list.length*(live[h].length>2?6:2));
  trees.set(h,list.length?learn(list,formsFor(live[h].length,own(h,live[h])),mods):Object.assign(learn([{v:[],y:0}],[],[])));leavesOf.delete(h);
 };
 // Try an action on a cell. Where it asks for a split, do each part.
 const divide=(cell,fork)=>fork.parts.map(p=>({...cell,free:p.drop!==undefined?cell.free.filter((_,j)=>j!==p.drop):p.whole!==undefined?cell.free.map((x,j)=>x&&j!==p.whole):cell.free,like:p(cell.like),env:new Map([...cell.env].map(([k,l])=>[k,p(l)])),start:cell.start&&new Map([...cell.start].map(([k,l])=>[k,p(l)])),input:cell.input&&cell.input.map(p)}));
 function each(cells,act){const todo=[...cells];while(todo.length){const c=todo.pop();spend(c.like.length+3>>2);free=c.free;try{act(c,todo)}catch(e){if(!(e instanceof Fork))throw e;todo.push(...divide(c,e))}}}
 function everything(vars){   // all integers for each variable
  const like=[0n,...vars.map(()=>0n)];
  return [{like,free:like.map((_,i)=>i>0),env:new Map(vars.map((v,i)=>[v,like.map((_,j)=>j===i+1?1n:0n)]))}];
 }
 const lines=(h,env)=>live[h].map(v=>env.get(v));
 function cellsOf(h,leaf){
  let m=leavesOf.get(h);
  if(!m){m=new Map();each(everything(live[h]),c=>{const l=live[h].length?findLine(trees.get(h),lines(h,c.env)):trees.get(h);if(!m.has(l.id))m.set(l.id,[]);m.get(l.id).push(c)});leavesOf.set(h,m)}
  return m.get(leaf.id)||[];
 }
 class Wrong{constructor(cell,why){this.cell=cell;this.why=why}}
 // What the guess says about a state at a head. A single state is run instead.
 function judge(h,env,wanted){
  const ls=lines(h,env);
  if(ls.every(flat)&&ls.every(l=>abs(l[0])<1000000n)){const how=R.settle(R.node(h,ls.map(l=>Number(l[0])+0)),2000);if(how===(reads?some?'halts':'never':how)&&how!=='long')return {how}}   // with a stream only some answers were tried
  const leaf=findLine(trees.get(h),ls);wanted(h,leaf);return {how:leaf.how,leaf};
 }
 // The next heads from here, along every choice.
 const ahead=(c,pc,env)=>{
  env=new Map(env);
  for(;;){spend(1);const s=code[pc];
   if(s.op==='end')return [{how:s.how}];
   if(s.op==='head'){let leaf=null;const j=judge(pc,env,(h,l)=>leaf=l);return [{how:j.how,h:pc,leaf}]}
   if(s.op==='choice')return ahead(c,pc+1,env).concat(ahead(c,s.no,env));
   if(s.op==='read')return s.ways.flatMap(w=>w.byte?bytes.flatMap(b=>ahead(c,w.to,new Map(env).set(w.name,fixed(BigInt(b),c.like)))):ahead(c,w.to,env));
   if(s.op==='set'){if(live[pc+1].includes(s.name))env.set(s.name,line(s.e,env,c.like));pc++}else if(s.op==='test')pc=same(line(s.e,env,c.like))?s.no:pc+1;else pc=s.to;
  }
 };
 /* Run a cell from pc. `visit` sees each head, and returns true to stop there. */
 function follow(cell,todo,visit,end){
  const c={...cell,env:new Map(cell.env)};free=c.free;
  for(;;){
   spend(c.like.length+3>>2);const s=code[c.pc];
   try{
    if(s.op==='end')return end(c,s.how);
    if(s.op==='head'){if(!c.fresh&&visit(c,c.pc,c.env))return;c.fresh=false;c.pc++}
    else if(s.op==='choice'){
     // To halt, every call has to. One call that never halts is enough for "never".
     if(c.any){
      const ways=ahead(c,c.pc+1,c.env).concat(ahead(c,s.no,c.env)),bad=ways.find(w=>w.how==='never');
      if(!bad)throw new Wrong(c,'every call halts');if(bad.leaf)c.want(bad.h,bad.leaf);return;
     }
     todo.push({...c,pc:s.no,env:new Map(c.env)});c.pc++;
    }else if(s.op==='read'){
     // Some stream runs forever if one answer leads to a state that does.
     if(c.any&&!some){const bad=ahead(c,c.pc,c.env).find(w=>w.how==='never');if(!bad)throw new Wrong(c,'every answer halts');if(bad.leaf)c.want(bad.h,bad.leaf);return}
     // Otherwise every answer counts. The byte is a new unknown from 0 upwards.
     for(const w of s.ways)if(!w.byte)todo.push({...c,pc:w.to,env:new Map(c.env)});
     else{
      const more=l=>[...l,0n],all=m=>m&&new Map([...m].map(([k,l])=>[k,more(l)])),like=more(c.like);
      const part={...c,pc:w.to,like,free:[...c.free,false],env:all(c.env),start:all(c.start),input:c.input?.map(more)};
      part.env.set(w.name,like.map((_,i)=>i===like.length-1?1n:0n));todo.push(part);
     }
     return;
    }else if(s.op==='set'){if(live[c.pc+1].includes(s.name))c.env.set(s.name,line(s.e,c.env,c.like));c.pc++}
    else if(s.op==='test')c.pc=same(line(s.e,c.env,c.like))?s.no:c.pc+1;
    else c.pc=s.to;
   }catch(e){if(!(e instanceof Fork))throw e;todo.push(...divide(c,e));return}
  }
 }
 const go=(cells,visit,end)=>{const todo=[...cells];while(todo.length)follow(todo.pop(),todo,visit,end)};

 function attempt(){
  const wanted=new Map(),queue=[];let alone=false;
  const want=(h,leaf)=>{const key=h+'|'+leaf.id;if(!wanted.has(key)){wanted.set(key,{h,leaf});queue.push({h,leaf})}};
  // From every input to the first head.
  const parts=[];
  go(everything(inputs).map(c=>({...c,pc:0,input:inputs.map(v=>c.env.get(v))})),(c,h,env)=>{
   const j=judge(h,env,want);parts.push({like:c.like,free:c.free,input:c.input,how:j.how});
   if(!j.leaf&&j.how==='halts'){const leaf=findLine(trees.get(h),lines(h,env));if(leaf.how==='halts')want(h,leaf);else alone=true}   // keep single runs rare
   return true;
  },(c,how)=>parts.push({like:c.like,free:c.free,input:c.input,how}));
  const halting=[];
  const begin=(h,leaf)=>cellsOf(h,leaf).map(c=>({...c,pc:h,fresh:true,start:c.env,home:h,trips:0}));
  const settleNever=(h,leaf)=>go(begin(h,leaf).map(c=>({...c,any:true,want})),(c,p,env)=>{if(judge(p,env,want).how!=='never')throw new Wrong(c,'leads to a state that halts');return true},(c,how)=>{throw new Wrong(c,'returns')});
  const drain=()=>{while(queue.length){const {h,leaf}=queue.pop();if(leaf.how==='never')settleNever(h,leaf);else halting.push({h,leaf})}};
  drain();
  // Find every halting part that can be reached, so that a rank is chosen for all of them.
  // One stream that halts: search for answers that return or make the rank smaller.
  const pickOne=(c,pc,env,trips,test)=>{
   env=new Map(env);
   for(;;){spend(1);const s=code[pc];
    if(s.op==='end')return s.how==='halts'?[]:null;
    if(s.op==='head'){
     let leaf=null;const j=judge(pc,env,(h,l)=>leaf=l),mine=leaf?[[pc,leaf]]:[];if(j.how!=='halts')return null;
     longest=Math.max(longest,trips+1);if(!j.leaf){ran=true;return []}
     const t=test(c,pc,env,trips+1);if(t!==null)return t?mine:null;
     const rest=pickOne(c,pc+1,env,trips+1,test);return rest&&[...mine,...rest];
    }
    if(s.op==='read'){
     for(const w of [...s.ways].sort((a,b)=>a.byte-b.byte))for(const b of w.byte?bytes:[0]){
      const got=pickOne(c,w.to,w.byte?new Map(env).set(w.name,fixed(BigInt(b),c.like)):env,trips,test);if(got)return got;
     }
     return null;
    }
    if(s.op==='set'){if(live[pc+1].includes(s.name))env.set(s.name,line(s.e,env,c.like));pc++}else if(s.op==='test')pc=same(line(s.e,env,c.like))?s.no:pc+1;else pc=s.to;
   }
  };
  let longest=0,ran=false;
  const halts=(c,p,env)=>{const j=judge(p,env,want);if(j.how!=='halts')throw new Wrong(c,'leads to a state that never halts');return j};
  if(some){   // which parts are reached depends on the answers that are chosen, so take all
   const all=t=>t.how?[t]:[...all(t.yes),...all(t.no)];
   if(halting.length)for(const h of heads)for(const l of all(trees.get(h)))if(l.how==='halts')want(h,l);
   drain();
  }else for(let i=0;i<halting.length;i++){
   go(begin(halting[i].h,halting[i].leaf),halts,(c,how)=>{if(how!=='halts')throw new Wrong(c,'not admitted')});drain();
  }
  // ---- A rank for the parts that halt
  let ranks=null;
  // Does the quantity have a floor on the cell? Each fall is checked at its own start. There
  // are finitely many cells, so the lowest of their floors holds for all of them.
  const floor=(r,env,c)=>r.size||amountLine(r,env,c.like).every((x,i)=>!i||x===0n||x>0n&&!c.free[i]);
  const bounded=(r,{h,leaf})=>r.size||cellsOf(h,leaf).every(c=>floor(r,c.env,c));
  const wantedHeads={has:p=>halting.some(q=>q.h===p)};
  function check(plan,far,parts){   // plan: {first, second: Map head -> rank}
   for(let i=0;i<parts.length;i++){
    const {h,leaf}=parts[i],second=plan.second.get(h);
    let failed=null;
    const falls=(c,p,env)=>{
     if(plan.first){const s=sign(lost(plan.first,c.start,env,c.like));if(s)return s>0&&floor(plan.first,c.start,c)}
     if(p!==h)return p>h;
     return !!second&&sign(lost(second,c.start,env,c.like))>0&&floor(second,c.start,c);
    };
    if(some){
     try{each(begin(h,leaf),c=>{
      const got=pickOne(c,h+1,c.env,0,(c,p,env,trips)=>falls(c,p,env)?true:trips>=far?false:null);
      if(!got)throw failed={h,cell:c};
     })}catch(e){if(e===failed)return failed;if(e instanceof Stop&&e.why==='large constant')return {h};throw e}
     if(queue.length)throw Error('A part was not proved');
     continue;
    }
    try{go(begin(h,leaf),(c,p,env)=>{
     const j=halts(c,p,env);
     const down=(j.leaf||wantedHeads.has(p))&&falls(c,p,env);   // may split, so count the trip after it
     c.trips++;longest=Math.max(longest,c.trips);
     if(down)return true;
     if(!j.leaf)return ran=true;   // a single state, already run to its end
     if(c.trips>=far)throw failed={h,cell:c};
     return false;
    },(c,how)=>{longest=Math.max(longest,c.trips+1);if(how!=='halts')throw new Wrong(c,'not admitted')})}catch(e){if(e===failed)return failed;if(e instanceof Stop&&e.why==='large constant')return {h};throw e}
    if(queue.length)throw Error('A part was not proved');
   }
   return null;
  }
  function choose(far){
   const hs=[...new Set(halting.map(p=>p.h))],common=live[hs[0]].filter(v=>hs.every(h=>live[h].includes(v)));
   // Which ranks fit the runs that are already known?
   const tests=new Map(hs.map(h=>{const l=sampleOf(h).filter(x=>x.how==='halts'&&x.height>far),k=Math.ceil(l.length/160);return [h,l.filter((_,i)=>i%k===0)]}));
   const passes=(h,first,second)=>{
    const vars=live[h];spend(40);
    return tests.get(h).every(x=>{
     let calls=0;
     const a=first&&amount(first,x,vars),b=second&&amount(second,x,vars);
     const ok=(y,t)=>{
      if(++calls%16===0)spend(1);
      if(first){const d=a-amount(first,y,live[y.pc]);if(d>0)return true;if(d===0&&y.pc!==h&&y.pc>h)return true;if(d===0&&y.pc===h&&second&&b>amount(second,y,vars))return true}
      else if(y.pc>h||y.pc===h&&second&&b>amount(second,y,vars))return true;
      return !!y.end||some&&!y.next||!!y.next&&t<far&&(y.exit&&some||y.next[some?'some':'every'](z=>ok(z,t+1)));
     };
     return !!x.end||some&&(!!x.exit||!x.next)||x.next[some?'some':'every'](y=>ok(y,1));
    });
   };
   let tries=0;
   for(const first of [null,...ranksFor(common,hs.length===1?own(hs[0],common):[])]){
    if(first&&!halting.every(p=>bounded(first,p)))continue;
    const options=new Map();let fits=true;
    for(const h of hs){
     const mine=halting.filter(p=>p.h===h),all=ranksFor(live[h],own(h,live[h])),sure=all.filter(r=>mine.every(p=>bounded(r,p))),fit=(l,k)=>{const o=[];for(const r of l)if(o.length<k&&passes(h,first,r))o.push(r);return o};
      const o=[...fit([null,...sure],6),...first?[]:fit(all.filter(r=>!sure.includes(r)),4)];
     if(!o.length){fits=false;break}options.set(h,o);
    }
    while(fits&&tries++<20){
     const plan={first,second:new Map(hs.map(h=>[h,options.get(h)[0]])),far};longest=0;ran=false;
     const bad=check(plan,far,halting);if(!bad)return {...plan,longest,ran:ran||alone};
     // Perhaps the guess is wrong there, and not the rank.
     if(bad.cell&&learnFrom(bad.cell))throw new Wrong(null,'a state of a halting part never halts');
     const o=options.get(bad.h);if(!o||o.length<2)break;o.shift();
    }
   }
   return null;
  }
  if(halting.length){for(const far of n>8?[...limits.unroll,n+4]:limits.unroll)if(!ranks)ranks=choose(far);if(!ranks)return {stuck:halting}}
  return {parts,ranks,wanted};
 }
 // Run some states of a cell. Do any of them contradict the tree?
 function learnFrom(cell){
  const start=cell.start||null,h=cell.home;
  let news=false;
  for(const p of picks(cell,16)){
   const at=l=>l.reduce((s,x,i)=>s+(i?x*p[i-1]:x),0n);
   let nodes;
   if(start)nodes=[R.node(h,live[h].map(v=>Number(at(start.get(v)))+0))];else nodes=R.begin(cell.input.map(l=>Number(at(l))+0)).next||[];
   for(const x of nodes){
    if(x.vals.some(v=>Math.abs(v)>1e6))continue;R.settle(x,3000);
    let row=[x];for(let i=0;i<6;i++){for(const y of row)if((some&&!y.how&&R.settle(y,limits.trips),y.how==='halts')||y.how==='never'||y.grows&&(y.vals.length<3||near(y.vals,3000))){
     y.must=true;const m=known.get(y.pc),key=y.vals.join();m.set(key,y);
     if(find(trees.get(y.pc),y.vals.map(BigInt)).how!==(y.how==='halts'?'halts':'never')){news=true;stale.add(y.pc)}
    }row=row.flatMap(y=>y.next||[])}
   }
  }
  return news;
 }
 const stale=new Set(heads);
 try{
  for(let round=0;round<limits.rounds+8*Math.max(0,n-2);round++){
   for(const h of stale)relearn(h);stale.clear();
   let r;
   try{r=attempt()}catch(e){
    if(!(e instanceof Wrong))throw e;if(note.all)note('round '+round+' '+e.why);
    if(e.cell&&!learnFrom(e.cell))return note('proof failed: '+e.why),null;
    continue;
   }
   if(r.stuck)return note('no rank'),null;
   note('proved in round '+round+', work '+work);if(n>2)work=Math.min(work,limits.work/2);
   return finish(r);
  }
  return note('too many rounds'),null;
 }catch(e){if(e instanceof Stop)return note(e.why),null;throw e}

 function finish({parts,ranks,wanted}){
  const says=args=>{   // for any integers
   const env=new Map(inputs.map((v,i)=>[v,[args[i]]]));let pc=0;
   for(;;){const s=code[pc];
    if(s.op==='end')return s.how;
    if(s.op==='head'){const leaf=find(trees.get(pc),lines(pc,env).map(l=>l[0]));return wanted.has(pc+'|'+leaf.id)?leaf.how:judge(pc,env,()=>{}).how}
    if(s.op==='set'){if(live[pc+1].includes(s.name))env.set(s.name,line(s.e,env,[0n]));pc++}else if(s.op==='test')pc=same(line(s.e,env,[0n]))?s.no:pc+1;else pc=s.to;
   }
  };
  /* One stream for these inputs: one that halts (question "some") or one that runs forever
     (question "every"). `again` is a part that brings the same state back. */
  const stream=(args,most=6)=>{
   const out=[],met=new Map();let n=R.begin(args.map(Number)).next?.[0];
   while(n){
    R.settle(n,limits.trips);
    if(some){
     if(n.how!=='halts')return null;
     if(n.exit)return {reads:[...out,...n.exit]};if(n.end||!n.next?.length)return {reads:out};
    }else{
     if(met.has(n))return {reads:out.slice(0,met.get(n)),again:out.slice(met.get(n))};
     if(out.length>=most)return {reads:out,open:true};
     met.set(n,out.length);
    }
    if(!n.next)return null;let best=-1;
    n.next.forEach((x,i)=>{
     if(some?x.how==='halts'&&(best<0||x.height<n.next[best].height):best<0&&judge(x.pc,new Map(live[x.pc].map((v,j)=>[v,[BigInt(x.vals[j])]])),()=>{}).how==='never')best=i;
    });
    if(best<0||met.size>200)return null;
    out.push(...(n.by?.[best]||[]));n=n.next[best];
   }
   return null;
  };
  const kinds=ranks?{first:ranks.first,second:[...ranks.second].map(([h,r])=>r&&{head:h,rank:r}).filter(Boolean),trips:ranks.longest,ran:ranks.ran}:null;
  const told=describe({parts,inputs,mods,says,roots,forms:formsFor(n,own(-1,inputs)),each});   // may give up
  proved=true;
  return {says,stream,heads:heads.length,ranks:kinds,inputs,work,seen:told.seen||[],describe:how=>told[how]};
 }
}

/* The bounds that make up a cell, read off the cell itself. Its inputs are c + M*p, so
   p = inverse of M * (inputs - c), and each p that is not free has to be at least 0.
   Null when M has no inverse in whole numbers. The result is checked like any other. */
function bounds({like,free,input}){
 const n=input.length;if(like.length!==n+1)return null;
 const m=input.map((l,i)=>[...l.slice(1),...input.map((_,j)=>i===j?1n:0n)]);
 for(let i=0;i<n;i++){
  // Whole-number steps bring one entry of the column to 1 or -1 and the others to 0.
  for(;;){
   let k=-1,more=false;for(let r=i;r<n;r++)if(m[r][i]){if(k<0)k=r;else{more=true;if(abs(m[r][i])<abs(m[k][i]))k=r}}
   if(k<0)return null;[m[i],m[k]]=[m[k],m[i]];if(!more)break;
   for(let r=i+1;r<n;r++){const q=m[r][i]/m[i][i];if(q)m[r]=m[r].map((x,j)=>x-q*m[i][j])}
  }
  if(abs(m[i][i])!==1n)return null;if(m[i][i]<0n)m[i]=m[i].map(x=>-x);
  for(let r=0;r<i;r++)if(m[r][i]){const q=m[r][i];m[r]=m[r].map((x,j)=>x-q*m[i][j])}
 }
 const atoms=[];
 for(let i=0;i<n;i++)if(!free[i+1]){
  let big=m[i].slice(n),lo=big.reduce((s,x,j)=>s+x*input[j][0],0n);
  const flip=big.find(Boolean)<0n;if(flip)big=big.map(x=>-x);
  const form=big.map(Number);atoms.push(flip?{key:form+'<',big,form,hi:-lo}:{key:form+'>',big,form,lo});
 }
 return atoms;
}

// ---- The two answers as conditions on the inputs, checked against every cell
function describe({parts,inputs,mods,says,roots,forms,each}){
 const of={halts:parts.filter(p=>p.how==='halts'),never:parts.filter(p=>p.how==='never')},env=new Map();
 const cells=how=>of[how].map(p=>({like:p.like,free:p.free,input:p.input,env}));
 if(!of.halts.length||!of.never.length)return {halts:of.halts.length?[{when:'always',holds:()=>true}]:[],never:of.never.length?[{when:'always',holds:()=>true}]:[]};
 // Learn one tree for the inputs. It has to agree with the proof on every cell.
 const seen=new Map(),add=v=>{const how=says(v.map(BigInt));if(how!=='out')seen.set(v.join(),{v,y:how==='halts'?1:0})};
 for(const v of roots)if(v.every(x=>Math.abs(x)<=12))add(v);
 const spot=(c,p)=>c.input.map(l=>Number(l.reduce((s,x,i)=>s+(i?x*p[i-1]:x),0n)));
 for(const how of ['halts','never'])for(const c of of[how])add(spot(c,picks(c,1)[0]));
 let tree=null;const split={halts:[],never:[]};
 for(let round=0;;round++){
  if(round===5||round===0&&inputs.length>8){
   const exact={halts:of.halts.map(bounds),never:of.never.map(bounds)};
   if([...exact.halts,...exact.never].every(Boolean)){Object.assign(split,exact);tree=null;break}
  }
  if(round>12+3*inputs.length)throw new Stop('no short description');
  tree=learn([...seen.values()],forms,mods);let wrong=0;
  for(const how of ['halts','never'])each(cells(how),c=>{if(findLine(tree,c.input).how!==how&&wrong++<40)for(const p of picks(c,7))add(spot(c,p))});
  if(!wrong)break;
 }
 // A part of the tree is a list of bounds and remainders.
 const holdsLine=(a,ls)=>{let s=fixed(0n,ls[0]);a.big.forEach((c,i)=>{if(c)s=plus(s,ls[i],c)});return a.m?a.rs.includes(remainder(s,a.m)):a.not!==undefined?!same(plus(s,fixed(a.not,s),-1n)):a.lo!==undefined?atLeast(plus(s,fixed(a.lo,s),-1n)):atLeast(plus(fixed(a.hi,s),s,-1n))};
 const holds=(a,v)=>{let s=0n;a.big.forEach((c,i)=>s+=c*v[i]);return a.m?a.rs.includes(mod(s,a.m)):a.not!==undefined?s!==a.not:a.lo!==undefined?s>=a.lo:s<=a.hi};
 const inside=(atoms,ls)=>atoms.every(a=>holdsLine(a,ls)),meets=(atoms,how)=>{
  for(const p of seen.values())if((p.y?'halts':'never')===how&&atoms.every(a=>holds(a,p.v.map(BigInt))))return true;
  let hit=false;each(cells(how),(c,todo)=>{if(!hit&&inside(atoms,c.input)){hit=true;todo.length=0}});return hit;
 };
 const covered=(regions,how)=>{let ok=true;each(cells(how),(c,todo)=>{if(!regions.some(r=>inside(r,c.input))){ok=false;todo.length=0}});return ok};
 const collect=(t,path)=>{
  if(!t.how){collect(t.yes,[...path,[t,true]]);collect(t.no,[...path,[t,false]]);return}
  const atoms=[],put=(q,o)=>{
   const old=atoms.find(a=>a.key===o.key);if(!old){atoms.push({...o,big:q.big,form:q.form});return}
   if(o.not!==undefined)return;
   if(o.lo!==undefined)old.lo=o.lo>old.lo?o.lo:old.lo;else if(o.hi!==undefined)old.hi=o.hi<old.hi?o.hi:old.hi;else old.rs=old.rs.filter(r=>o.rs.includes(r));
  };
  for(const [q,yes] of path){
   if(q.m){const rs=Array.from({length:Number(q.m)},(_,i)=>BigInt(i)).filter(i=>(i===q.r)===yes);put(q,{key:q.form+'%'+q.m,m:q.m,rs})}
   else if(q.eq){if(yes){put(q,{key:q.form+'>',lo:q.c});put(q,{key:q.form+'<',hi:q.c})}else put(q,{key:q.form+'!'+q.c,not:q.c})}
   else put(q,yes?{key:q.form+'>',lo:q.c}:{key:q.form+'<',hi:q.c-1n});
  }
  split[t.how].push(atoms);
 };
 if(tree)collect(tree,[]);
 const cost=a=>a.form.reduce((s,x)=>s+Math.abs(x),0)+(a.m?3+a.rs.length:0),out={};
 for(const how of ['halts','never']){
  const other=how==='halts'?'never':'halts';let list=[];
  for(let atoms of split[how]){
   for(const a of [...atoms].sort((x,y)=>cost(y)-cost(x))){const less=atoms.filter(x=>x!==a);if(!meets(less,other))atoms=less}
   list.push(atoms);
  }
  list.sort((a,b)=>a.length-b.length);
  for(const r of [...list].reverse()){const rest=list.filter(x=>x!==r);if(rest.length&&covered(rest,how))list=rest}
  // Is there a shorter way to say it, with one or two of the same questions at a time?
  const flip=a=>a.not!==undefined?null:a.m?{...a,rs:Array.from({length:Number(a.m)},(_,i)=>BigInt(i)).filter(i=>!a.rs.includes(i))}:a.lo!==undefined?{key:a.key,big:a.big,form:a.form,hi:a.lo-1n}:{key:a.key,big:a.big,form:a.form,lo:a.hi+1n};
  const pool=new Map(),id=a=>a.form+'|'+[a.lo,a.hi,a.not,a.m,a.rs],put=a=>{if(a&&(!a.m||a.rs.length))pool.set(id(a),a)};
  for(const l of [list,out[other]?.atoms||split[other]])for(const r of l){
   r.forEach(a=>{put(a);put(flip(a))});
   for(const a of r)for(const b of r)if(a.lo!==undefined&&a.lo===b.hi&&a.form.join()===b.form.join())put({key:a.form+'!',big:a.big,form:a.form,not:a.lo});
  }
  const atoms=[...pool.values()].slice(0,40),pts=[...seen.values()],mine=pts.filter(p=>(p.y?'halts':'never')===how).map(p=>p.v.map(BigInt)),theirs=pts.filter(p=>(p.y?'halts':'never')===other).map(p=>p.v.map(BigInt));
  const yes=atoms.map(a=>mine.map(v=>holds(a,v))),no=atoms.map(a=>theirs.map(v=>holds(a,v))),tries=[];
  for(let i=0;i<atoms.length;i++)for(let j=i;j<(inputs.length>6?i+1:atoms.length);j++)if(!no[i].some((x,k)=>x&&no[j][k])){
   const c=cost(atoms[i])+(i===j?0:cost(atoms[j]))+2;tries.push({r:i===j?[atoms[i]]:[atoms[i],atoms[j]],c,at:yes[i].map((x,k)=>x&&yes[j][k])});
  }
  const price=l=>l.reduce((s,r)=>s+2+r.reduce((t,a)=>t+cost(a),0),0),short=[],open=mine.map(()=>true);
  while(open.some(Boolean)&&short.length<8){
   let best=null;for(const t of tries){let g=0;t.at.forEach((x,k)=>{if(x&&open[k])g++});const s=g/t.c;if(g&&(!best||s>best.s))best={s,t}}
   if(!best)break;tries.splice(tries.indexOf(best.t),1);
   if(meets(best.t.r,other))continue;
   short.push(best.t.r);best.t.at.forEach((x,k)=>{if(x)open[k]=false});
  }
  if(!open.some(Boolean)){
   let l=short;for(const r of [...l].reverse()){const rest=l.filter(x=>x!==r);if(rest.length&&covered(rest,how))l=rest}
   if(price(l)<price(list)&&covered(l,how))list=l;
  }
  if(!covered(list,how)||list.some(r=>meets(r,other)))throw Error('A printed condition is wrong');
  // Say it in the order of the inputs.
  const place=a=>a.form.reduce((s,x,i)=>x&&s<0?i:s,-1)*100+a.form.filter(Boolean).length+(a.m?50:0),first=r=>r.length?place(r[0]):0;
  list=list.map(r=>[...r].sort((a,b)=>place(a)-place(b))).sort((a,b)=>a.length-b.length||first(a)-first(b));
  out[how]=list.map(atoms=>({when:words(atoms,inputs),holds:v=>atoms.every(a=>holds(a,v))}));out[how].atoms=list;
 }
 out.seen=[...seen.values()].map(p=>p.v);
 return out;
}
function words(atoms,names){
 const side=(form,s)=>form.map((c,i)=>c*s>0?(Math.abs(c)===1?'':Math.abs(c)+' * ')+names[i]:'').filter(Boolean).join(' + '),shift=(t,c)=>c?t+(c>0n?' + ':' - ')+abs(c):t,out=[],used=new Set();
 const whole=form=>form.map((c,i)=>c?(c<0?' - ':' + ')+(Math.abs(c)===1?'':Math.abs(c)+' * ')+names[i]:'').join('').replace(/^ \+ /,'').replace(/^ - /,'-');
 for(const a of atoms){
  if(used.has(a))continue;used.add(a);
  if(a.m){const t=whole(a.form);out.push(a.m===2n?t+' is '+(a.rs[0]?'odd':'even'):t+' leaves '+(a.rs.length<2?a.rs[0]:a.rs.slice(0,-1).join(', ')+' or '+a.rs.at(-1))+' when divided by '+a.m);continue}
  const twin=a.not!==undefined?null:atoms.find(b=>b!==a&&!b.m&&b.not===undefined&&b.form.join()===a.form.join()),lo=a.lo??twin?.lo,hi=a.hi??twin?.hi;if(twin)used.add(twin);
  const L=side(a.form,1),N=side(a.form,-1),vs=c=>N?shift(N,c):String(c);
  if(a.not!==undefined){out.push(L?L+' != '+vs(a.not):N+' != '+-a.not);continue}
  if(!L){out.push(...(hi!==undefined?[N+' >= '+-hi]:[]),...(lo!==undefined?[N+' <= '+-lo]:[]));continue}
  if(lo!==undefined&&lo===hi)out.push(L+' == '+vs(lo));
  else if(lo!==undefined&&hi!==undefined&&!N)out.push(lo+' <= '+L+' <= '+hi);
  else{if(lo!==undefined)out.push(N&&lo===1n?L+' > '+N:L+' >= '+vs(lo));if(hi!==undefined)out.push(N&&hi===-1n?L+' < '+N:L+' <= '+vs(hi))}
 }
 return out.join(' and ')||'always';
}
return {predict,limits};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Regions;
