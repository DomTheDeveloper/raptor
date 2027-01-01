/* Predict which inputs halt, then prove it for every integer.
   The guess comes from running small inputs: a pattern of ranges and remainders.
   The proof runs whole classes of inputs at once. A cell stands for all t from lo
   to hi, and each variable is a line a + b*t with exact integers. Whenever a test or
   a division would treat two inputs of a cell differently, the cell is split.
     halts   the class returns, or reaches a state that a smaller number passed through
     never   every class leads only to classes that never halt
   A wrong guess fails the proof, so it can do no harm. One integer input only. */
const Prediction=(()=>{
'use strict';
const limits={runs:240,trips:400,far:60,work:120000,families:40,period:60};
const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
const floor=(a,b)=>{if(b<0n){a=-a;b=-b}const q=a/b;return a%b<0n?q-1n:q},ceil=(a,b)=>-floor(-a,b);

// ---- The function as a flat list of steps
const flat=typeof module!=='undefined'&&module.exports?require('./theory.js').flat:Theory.flat,plain=e=>flat(e)||(e.k==='logic'?{...e,a:plain(e.a),b:plain(e.b)}:e);
function flatten(f){
 if(f.params.length!==1||f.params[0].type!=='int'||f.skeleton||f.externalIO||f.usesFinite||f.maybe||f.failures?.length)return null;
 const code=[],num=v=>({k:'num',v}),bin=(op,a,b)=>({k:'binary',op,a,b}),p=f.params[0],me={k:'name',name:p.name};
 const names=(e,out=new Set())=>{if(e.k==='name')out.add(e.name);for(const x of [e.a,e.b,...(e.args||[])])if(x)names(x,out);return out};
 const fine=e=>e.k==='num'||e.k==='name'||(e.k==='binary'&&['+','-','*','/','%','==','!=','<','<=','>','>='].includes(e.op)||e.k==='logic')&&fine(e.a)&&fine(e.b)||e.k==='call'&&['min','max'].includes(e.name)&&e.args.every(fine);
 let ok=true;const use=e=>{if(!e||!fine(e))ok=false;return e};
 const block=body=>{for(const s of body){
  if(!ok)return;
  if(s.k==='let'||s.k==='var'||s.k==='set')code.push({op:'set',name:s.name,e:use(s.e)});
  else if(s.k==='return')code.push({op:'end',how:'halts'});
  else if(s.k==='print'){if(s.e)use(s.e)}
  else if(s.k==='if'){
   const t={op:'test',e:use(plain(s.e))};code.push(t);block(s.yes);
   if(s.no?.length){const g={op:'go'};code.push(g);t.no=code.length;block(s.no);g.to=code.length}else t.no=code.length;
  }else if(s.k==='while'){
   const at=code.length,t={op:'test',e:use(plain(s.e))};code.push({op:'head'},t);block(s.body);code.push({op:'go',to:at});t.no=code.length;
  }else ok=false;
 }};
 const asks=[];
 for(const v of [p.floor,p.domain?.[0]])if(v!==undefined)asks.push(bin('>=',me,num(v)));
 for(const v of [p.ceiling,p.domain?.[1]])if(v!==undefined)asks.push(bin('<=',me,num(v)));
 if(p.nonzero)asks.push(bin('!=',me,num(0n)));
 for(const s of f.requires)asks.push(s.e);
 const outs=asks.map(e=>{const t={op:'test',e:use(e)};code.push(t);return t});
 block(f.body);for(const t of outs)t.no=code.length;
 code.push({op:'end',how:'out'});
 if(!ok)return null;
 // Which variables can still change a decision, at each step.
 const live=code.map(()=>new Set());
 for(let again=true;again;){again=false;for(let i=code.length-1;i>=0;i--){
  const c=code[i],s=live[i],n=s.size,add=xs=>xs.forEach(x=>s.add(x));
  if(c.op==='set'){for(const x of live[i+1])if(x!==c.name)s.add(x);if(live[i+1].has(c.name))add(names(c.e))}
  else if(c.op==='go')add(live[c.to]);else if(c.op!=='end'){add(live[i+1]);if(c.op==='test'){add(names(c.e));add(live[c.no])}}
  if(s.size!==n)again=true;
 }}
 return {code,live,input:p.name};
}

class Curve{}   // Thrown when something is not a line, or too much work. Then there is no prediction.
const truth={'==':d=>d===0n,'!=':d=>d!==0n,'<':d=>d<0n,'<=':d=>d<=0n,'>':d=>d>0n,'>=':d=>d>=0n};
function value(e,env){   // one input
 if(e.k==='num')return BigInt(e.v);if(e.k==='name')return env.get(e.name);
 if(e.k==='logic'){const a=value(e.a,env);return (a===0n)===(e.op==='and')?a:value(e.b,env)}
 const a=value(e.a||e.args[0],env),b=value(e.b||e.args[1],env);
 if(e.k==='call')return (e.name==='min')===(a<b)?a:b;
 if((e.op==='/'||e.op==='%')&&b===0n)throw new Curve();
 return truth[e.op]?BigInt(truth[e.op](a-b)):e.op==='+'?a+b:e.op==='-'?a-b:e.op==='*'?a*b:e.op==='/'?a/b:a%b;
}
/* The same as value, as a function of the numbers in their places. A step is followed many
   thousand times, so it is taken apart only once. */
function ready(e,place){
 if(e.k==='num'){const v=BigInt(e.v);return ()=>v}
 if(e.k==='name'){const i=place(e.name);return s=>s[i]}
 const f=ready(e.a||e.args[0],place),g=ready(e.b||e.args[1],place);
 if(e.k==='logic')return e.op==='and'?s=>{const a=f(s);return a===0n?a:g(s)}:s=>{const a=f(s);return a===0n?g(s):a};
 if(e.k==='call')return e.name==='min'?s=>{const a=f(s),b=g(s);return a<b?a:b}:s=>{const a=f(s),b=g(s);return a<b?b:a};
 switch(e.op){
  case '+':return s=>f(s)+g(s);case '-':return s=>f(s)-g(s);case '*':return s=>f(s)*g(s);
  case '/':return s=>{const a=f(s),b=g(s);if(b===0n)throw new Curve();return a/b};
  case '%':return s=>{const a=f(s),b=g(s);if(b===0n)throw new Curve();return a%b};
  case '==':return s=>f(s)===g(s)?1n:0n;case '!=':return s=>f(s)!==g(s)?1n:0n;
  case '<':return s=>f(s)<g(s)?1n:0n;case '<=':return s=>f(s)<=g(s)?1n:0n;
  case '>':return s=>f(s)>g(s)?1n:0n;default:return s=>f(s)>=g(s)?1n:0n;
 }
}
class Split{constructor(parts){this.parts=parts}}   // parts: [from,to] ranges of t, or {by:q}
const at=(l,t)=>l[0]+l[1]*t;
/* The sign of a line over the cell, or a split where it changes. */
function sign(l,c){
 if(l[1]===0n)return l[0]>0n?1:l[0]<0n?-1:0;
 const up=l[1]>0n,low=at(l,c.lo),end=c.hi===null?(up?1n:-1n):at(l,c.hi);
 if(low>0n&&(up||end>0n))return 1;if(low<0n&&(!up||end<0n))return -1;
 if(c.hi!==null&&c.lo===c.hi)return 0;
 // First t on the far side of zero, and the point where the line is zero.
 const z=floor(-l[0],l[1]),zero=at(l,z)===0n,parts=[[c.lo,zero?z-1n:z],...(zero?[[z,z]]:[]),[z+1n,c.hi]];
 throw new Split(parts.filter(([a,b])=>b===null||a<=b));
}
function line(e,env,c){
 if(e.k==='num')return [BigInt(e.v),0n];if(e.k==='name')return env.get(e.name);
 if(e.k==='logic'){const a=line(e.a,env,c);return (a[0]===0n)===(e.op==='and')?a:line(e.b,env,c)}
 const a=line(e.a||e.args[0],env,c),b=line(e.b||e.args[1],env,c),d=[a[0]-b[0],a[1]-b[1]];
 if(e.k==='call')return (e.name==='min')===(sign(d,c)<0)?a:b;
 if(truth[e.op])return [BigInt(truth[e.op](BigInt(sign(d,c)))),0n];
 if(e.op==='+')return [a[0]+b[0],a[1]+b[1]];if(e.op==='-')return d;
 if(e.op==='*'){if(a[1]===0n)return [a[0]*b[0],a[0]*b[1]];if(b[1]===0n)return [a[0]*b[0],a[1]*b[0]];throw new Curve()}
 if(b[1]!==0n||b[0]===0n)throw new Curve();
 const m=abs(b[0]),s=sign(a,c),q=m/gcd(m,a[1]);
 if(q>1n){if(q>64n)throw new Curve();throw new Split({by:q})}
 // Now a keeps its sign and its remainder over the whole cell.
 const r=s<0?-(-at(a,c.lo)%m):at(a,c.lo)%m;
 return e.op==='%'?[r,0n]:[(a[0]-r)/b[0],a[1]/b[0]];
}

/* The halting machine, the cost analysis and the compiler ask this about the same steps.
   The answer depends on the steps only, so it is kept. */
const asked_=new Map();
function predict(f,note,{halts:only=false}={}){   // only: null unless every input that is let in halts
 const flat=flatten(f);if(!flat)return null;
 const key=JSON.stringify([flat.input,flat.code,flat.live.map(s=>[...s])],(k,v)=>typeof v==='bigint'?String(v):k==='line'?undefined:v);
 let old;if(!note){old=asked_.get(key);if(old===undefined&&only)old=asked_.get('only '+key)}
 if(old!==undefined)return only&&old?.never?null:old;
 // To prove which inputs never halt is a long way, so whoever asks only about halting does not go it.
 const r=predict_(flat,note,only);if(asked_.size>=16)asked_.delete(asked_.keys().next().value);asked_.set(only&&!r?'only '+key:key,r);return r;
}
function predict_(flat,note=()=>{},only=false){
 const {code,live,input}=flat;let work=0;
 let parts=1n;for(const c of code)if(c.e)(function look(e){if(e.k==='binary'&&(e.op==='%'||e.op==='/')&&e.b.k==='num'&&BigInt(e.b.v)>1n&&parts<1000n)parts=parts/gcd(parts,BigInt(e.b.v))*BigInt(e.b.v);for(const x of [e.a,e.b,...e.args||[]])if(x)look(x)})(c.e);
 const spend=n=>{if((work+=n)>limits.work)throw new Curve()};
 // ---- Guess
 let trips=0,cap=limits.trips,tops=new Map();   // of the last run, and how far each number was from 0
 const places=new Map(),place=n=>{let i=places.get(n);if(i===undefined)places.set(n,i=places.size);return i};
 const steps=code.map((c,i)=>({op:c.op,how:c.how,to:c.to,no:c.no,f:c.e&&ready(c.e,place),kept:c.op==='set'&&live[i+1].has(c.name),at:c.op==='set'?place(c.name):0,live:[...live[i]].map(place)}));
 const far=1n<<200n,vast=1n<<4000n;
 function run(pc,env){   // 'halts', 'out', 'never' for a repeat, or 'long'
  const s=[],high=[],met=[];for(const [n,v] of env)s[place(n)]=v;
  const names=()=>{const all=[...places.keys()];tops=new Map(met.map(i=>[all[i],high[i]]))};
  trips=0;let power=1,lap=0,saved=-1,old=[];
  for(;;){
   const c=steps[pc];
   if(c.op==='set'){if(c.kept){const v=c.f(s);if(v>far||v<-far){names();return 'long'}s[c.at]=v}pc++}
   else if(c.op==='test')pc=c.f(s)?pc+1:c.no;else if(c.op==='go')pc=c.to;
   else if(c.op==='end'){names();return c.how}
   else{
    if(++trips>cap){spend(cap/20);names();return 'long'}
    const l=c.live;
    for(const i of l){const v=s[i]<0n?-s[i]:s[i];if(high[i]===undefined){high[i]=v;met.push(i)}else if(high[i]<v)high[i]=v}
    // The same place with the same numbers as before: it goes round.
    if(saved===pc){let same=true;for(let k=0;k<l.length;k++)if(s[l[k]]!==old[k]){same=false;break}if(same){names();return 'never'}}
    if(++lap===power){power*=2;lap=0;saved=pc;old=l.map(i=>s[i])}
    pc++;
   }
  }
 }
 /* How long a run of a proved class takes, by u, the number in its family: at most
      lin * u + log * digits(u) + c trips. A state that a smaller number passed through is
      a round, and there are at most u of these. If the smaller number is at most p * u with
      p < 1, there are at most digits(u) / log2(1 / p) rounds. All numbers stay below r * u + c. */
 const wider=(m,by)=>{for(const [x,v] of by)if(!(m.get(x)>=v))m.set(x,v)},digits=v=>abs(v).toString(2).length,most_=(a,b)=>a>b?a:b;
 const reach=(l,u,c)=>{   // a line in t as r * u + c, where u is a line as well
  if(c.hi!==null||u[1]<=0n)return [0n,c.hi===null?null:most_(abs(at(l,c.lo)),abs(at(l,c.hi)))];
  const r=-floor(-abs(l[1]),u[1]);return [r,abs(l[0])+r*abs(u[0])+r*abs(u[1]*c.lo)];
 };
 function pace(F,p){
  const steep=q=>Number(q.m[1])/Number(q.u[1]);let share=0,shift=0,floor_=1,J=0;
  for(const q of p.self){J=Math.max(J,q.j);if(q.hi!==null){floor_=Math.max(floor_,Number(at(q.u,q.hi))+1);continue}if(q.u[1]<=0n)return null;share=Math.max(share,steep(q))}
  for(const q of p.self)if(q.hi===null)shift=Math.max(shift,Number(q.m[0])-steep(q)*Number(q.u[0]));
  const out={lin:0n,log:0n,c:0n,high:new Map()},put=(x,[r,c])=>{const o=out.high.get(x)||[0n,0n];out.high.set(x,[most_(o[0],r),most_(o[1],c)])};
  for(const q of p.out){
   if(!q.H.pace)return null;const P=q.H.pace,[a,b]=reach(q.m,q.u,q);if(b===null)return null;
   out.lin=most_(out.lin,P.lin*a);out.log=most_(out.log,P.log);out.c=most_(out.c,P.lin*b+P.log*BigInt(digits(a+b))+P.c+BigInt(q.j));
   for(const [x,[r,c]] of P.high)put(x,[r*a,r*b+c]);
  }
  for(const [x,l,u,c] of p.lines){const w=reach(l,u,c);if(w[1]===null)return null;put(x,w)}
  for(const [x,v] of p.tops)put(x,[0n,v]);
  out.c=most_(out.c,BigInt(p.ends));
  if(J&&share<.999){const p_=(1+share)/2,N=Math.max(floor_,Math.ceil(shift/(p_-share))+1);out.log+=BigInt(Math.ceil(J/Math.log2(1/p_)));out.c+=BigInt(J)*BigInt(N+1)}
  else if(J){out.lin+=BigInt(J);out.c+=BigInt(J)}
  return out;
 }
 const families=[],need=new Set();let size=0;   // need: those whose answer 'never' is used
 const start=(F,u)=>new Map([...F.env].map(([n,l])=>[n,at(l,u)]));
 function family(pc,env){   // some runs are long only because their numbers are large
  try{return family0(pc,env)||(cap=5*limits.trips,family0(pc,env))}finally{cap=limits.trips}
 }
 function family0(pc,env){
  const G={pc,env,index:families.length,seen:[],trips:[],proved:false,tops:new Map()};
  for(let u=0n;u<BigInt(limits.runs);u++){G.seen.push(run(pc,start(G,u)));G.trips.push(trips);if(G.seen.at(-1)==='halts')wider(G.tops,tops);spend(2+Math.floor(trips/20))}
  const v=G.seen.map(x=>x==='long'?'never':x),n=v.length;
  for(let p=1;p<=limits.period&&!G.period;p++){
   let t=n-p;while(t>0&&v[t-1]===v[t-1+p])t--;
   if(t<=n/2&&n-t>=3*p){G.period=p;G.from=t}
  }
  if(!G.period||G.from>0&&cap===limits.trips&&G.seen.slice(0,G.from).includes('halts')&&!v.slice(G.from).includes('halts')&&G.seen.includes('long'))return null;
  G.says=u=>u<BigInt(n)?v[Number(u)]:v[G.from+Number((u-BigInt(G.from))%BigInt(G.period))];
  families.push(G);return G;
 }
 // ---- Prove
 // S(t) = G(s(t)) for a line s that stays inside G.
 function match(G,pc,env,c){
  if(G.pc!==pc)return null;
  const keep=[...live[pc]],v=keep.find(x=>G.env.get(x)[1]!==0n);if(!v)return null;
  const g=G.env.get(v),l=env.get(v);
  if(l[1]%g[1]||(l[0]-g[0])%g[1])return null;
  const s=[(l[0]-g[0])/g[1],l[1]/g[1]];
  if(at(s,c.lo)<0n||(c.hi===null?s[1]<0n:at(s,c.hi)<0n))return null;
  for(const x of keep){const g=G.env.get(x),l=env.get(x);if(l[0]!==g[0]+g[1]*s[0]||l[1]!==g[1]*s[1])return null}
  return s;
 }
 // Does G say `how` at s(t) for every t of the cell? After G.from its answers repeat.
 function agrees(G,s,c,how){
  const far=s[1]===0n?c.lo:c.lo+BigInt(G.from+G.period),end=c.hi!==null&&c.hi<far?c.hi:far;
  if(s[1]<0n&&c.hi-c.lo>1000n)return false;
  spend(Number((s[1]<0n?c.hi:end)-c.lo)/8);
  for(let t=c.lo;t<=(s[1]<0n?c.hi:end);t++)if(G.says(at(s,t))!==how)return false;
  return true;
 }
 /* Run every member of a cell of F together. At each loop head `visit` may settle
    the cell. True if all parts end as `how` or are settled. */
 function follow(F,cell,how,visit,see,far){
  const todo=[{...cell,pc:F.pc,env:F.env,u:[0n,1n],trips:0}];let longest=0,most=0;
  while(todo.length){
   const c=todo.pop();
   if(c.hi===null&&c.lo){const j=c.lo,put=([a,b])=>[a+b*j,b];c.lo=0n;c.u=put(c.u);c.env=new Map([...c.env].map(([n,l])=>[n,put(l)]))}
   for(let first=c.trips===0&&code[c.pc].op==='head';;first=false){
    spend(1);const s=code[c.pc];
    if(s.op==='end'){if(s.how!==how)return false;longest=Math.max(longest,c.trips);most=Math.max(most,c.trips);break}
    if(s.op==='go'){c.pc=s.to;continue}
    if(s.op==='head'){
     see?.(c,c.u);
     if(!first&&visit(c)){most=Math.max(most,c.trips);break}
     // Every member is in the same state here, so one run answers for all of them.
     if((c.lo!==c.hi||c.trips===limits.far)&&[...live[c.pc]].every(x=>c.env.get(x)[1]===0n)){
      const r=run(c.pc,new Map([...live[c.pc]].map(x=>[x,c.env.get(x)[0]])));
      if(r===(how==='none'?'never':how)){longest=Infinity;most=Math.max(most,c.trips+trips);if(far)wider(far,tops);break}
      if(r!=='long')return false;
     }
     if(++c.trips>(c.lo===c.hi?400:limits.far))return false;
     c.pc++;continue;
    }
    try{
     if(s.op==='set'){
      // A number that is squared on every trip soon has more digits than there is room for.
      if(live[c.pc+1].has(s.name)){const l=line(s.e,c.env,c);if(l.some(v=>v>vast||v<-vast))return false;c.env=new Map(c.env).set(s.name,l)}
      c.pc++;
     }
     else c.pc=line(s.e,c.env,c)[0]?c.pc+1:s.no;
    }catch(x){
     if(!(x instanceof Split))throw x;
     if(x.parts.by){
      // t = q*t2 + j
      const q=x.parts.by,put=j=>([a,b])=>[a+b*j,b*q];
      for(let j=0n;j<q;j++){
       const lo=ceil(c.lo-j,q),hi=c.hi===null?null:floor(c.hi-j,q);if(hi!==null&&lo>hi)continue;
       todo.push({...c,lo,hi,u:put(j)(c.u),env:new Map([...c.env].map(([n,l])=>[n,put(j)(l)]))});
      }
     }else for(const [lo,hi] of x.parts)todo.push({...c,lo,hi});
     break;
    }
   }
  }
  return {longest,most};
 }
 // The classes of a family with one answer: single numbers first, then a + period*t.
 function* cells(G){
  for(let u=0;u<G.from;u++)yield {how:G.says(BigInt(u)),lo:BigInt(u),hi:BigInt(u),seen:G.seen[u],trips:G.trips[u]};
  for(let r=0;r<G.period;r++)yield {how:G.says(BigInt(G.from+r)),r:BigInt(G.from+r)};
 }
 const inside=(G,c)=>c.r===undefined?[G,{lo:c.lo,hi:c.hi}]:[{...G,env:new Map([...G.env].map(([n,[a,b]])=>[n,[a+b*c.r,b*BigInt(G.period)]]))},{lo:0n,hi:null}];
 function never(F){   // every such class leads only to others
  let all=true;F.shown??=new Set();
  for(const c of [...cells(F)].reverse())if(c.how==='never'&&c.seen!=='never'&&!F.shown.has(c.r??'at '+c.lo)){
   const [G,cell]=inside(F,c);
   if(follow(G,cell,'none',s=>{
    if(families.some(H=>{const m=match(H,s.pc,s.env,s);if(!m||!agrees(H,m,s,'never'))return false;need.add(H);return true}))return true;
    if(s.hi===null&&families.length<limits.families&&[...live[s.pc]].some(x=>s.env.get(x)[1]!==0n)){
     // A new kind of state. Its own turn to be proved comes later.
     const H=family(s.pc,s.env);if(H&&agrees(H,[0n,1n],{lo:0n,hi:null},'never')){need.add(H);return true}if(H)families.pop();
    }
    return false;
   }))F.shown.add(c.r??'at '+c.lo);else all=false;
  }
  return all;
 }
 function halts(F,asked,steep){   // by induction on the number in the family; `steep` wants it to be 3/4 of what it was or less
  const reason={longest:0,smaller:false},p={self:[],out:[],lines:[],tops:new Map(F.tops),ends:0};
  for(const c of cells(F))if(c.how==='halts'&&c.seen==='halts'){reason.longest=Math.max(reason.longest,c.trips);p.ends=Math.max(p.ends,c.trips)}
  else if(c.how!=='never'&&c.seen!==c.how){
   const [G,cell]=inside(F,c),scale=c.r===undefined?[0n,1n]:[c.r,BigInt(F.period)];
   const done=follow(G,cell,c.how,s=>{
    if(c.how==='out')return false;
    const u=[scale[0]+scale[1]*s.u[0],scale[1]*s.u[1]];
    for(const H of families){
     const m=match(H,s.pc,s.env,s);if(!m)continue;
     const down=[u[0]-m[0],u[1]-m[1]];
     if((H!==F?H.proved:at(down,s.lo)>0n&&(s.hi===null?down[1]>=0n:at(down,s.hi)>0n))&&(!steep||(H===F?s.hi!==null||4n*m[1]<=3n*u[1]:H.pace?.lin===0n))&&agrees(H,m,s,'halts')){reason.smaller=true;p[H!==F?'out':'self'].push({H,m,u,lo:s.lo,hi:s.hi,j:s.trips});return true}
    }
    // States that come back later can be proved first.
    if(s.hi===null&&s.trips<=6&&!families.some(H=>match(H,s.pc,s.env,s))&&[...live[s.pc]].some(x=>s.env.get(x)[1]!==0n))asked.push([s.pc,s.env]);
    return false;
   },(s,u)=>{if(c.how==='halts')for(const x of live[s.pc])p.lines.push([x,s.env.get(x),[scale[0]+scale[1]*u[0],scale[1]*u[1]],{lo:s.lo,hi:s.hi}])},p.tops);
   if(!done)return false;
   if(c.how==='halts')p.ends=Math.max(p.ends,done.most);
   reason.longest=Math.max(reason.longest,done.longest);
  }
  const found=pace(F,p);if(steep){if(found?.lin===0n)F.pace=found;return true}
  F.reason=reason;F.pace=found;F.proved=true;
  // One round falls by a constant. Perhaps a few of them together fall by a share.
  if(found?.lin>0n){const was=work;try{halts(F,[],true)}catch(e){if(!(e instanceof Curve))throw e}work=was}
  return true;
 }
 try{
  const up=family(0,new Map([[input,[0n,1n]]])),down=family(0,new Map([[input,[-1n,-1n]]]));
  if(!up||!down)return note('no pattern '+[up,down].map(x=>x?'ok':families.last)),null;
  for(let round=0;round<8&&!families.every(F=>F.proved);round++){
   const asked=[];let gained=false;
   for(const F of families)if(!F.proved&&halts(F,asked))gained=true;
   // x = 21 + 15t, then 18 + 15t and so on: all of them are x = 3u.
   for(const [pc,env] of asked.slice()){const keep=[...live[pc]].filter(x=>env.get(x)[1]!==0n);if(keep.length!==1||live[pc].size!==1)continue;const [a,b]=env.get(keep[0]),m=gcd(b,parts);if(b>m)asked.unshift([pc,new Map([[keep[0],[((a%m)+m)%m,m]]])])}
   for(const [pc,env] of asked)if(families.length<limits.families&&!families.some(H=>match(H,pc,env,{lo:0n,hi:null}))&&family(pc,env))gained=true;
   if(!gained)break;
  }
  if(!up.proved||!down.proved)return note('halting not proved; families '+families.length+' '+families.map(F=>F.proved?1:0).join('')),null;
  if(only)for(const F of [up,down])if([...cells(F)].some(c=>c.how==='never'))return null;
  // A family may need one that is found later, so go round until nothing changes.
  need.add(up).add(down);
  for(let open=need.size,was=Infinity;open;){
   if(open>=was&&need.size===size)return note('never not proved'),null;
   was=open;size=need.size;open=0;
   for(const F of need)if(!F.closed&&!(F.closed=never(F)))open++;
  }
  const says=a=>a>=0n?up.says(a):down.says(-1n-a),longest=Math.max(up.reason.longest,down.reason.longest);
  return {never:[up,down].some(F=>[...cells(F)].some(c=>c.how==='never')),says,from:-1n-BigInt(down.from),to:BigInt(up.from),period:BigInt(up.period*down.period)/gcd(BigInt(up.period),BigInt(down.period)),longest,smaller:up.reason.smaller||down.reason.smaller,pace:up.pace&&down.pace&&[up.pace,down.pace],work};
 }catch(e){if(e instanceof Curve)return note(work>limits.work?'out of work':'curve'),null;throw e}
}
/* All integers with one answer, as few plain conditions. Numbers that the program
   does not admit may fall on either side. */
function describe(p,how){
 const is=a=>p.says(a)===how,ok=a=>is(a)||p.says(a)==='out',P=p.period,out=[],covered=[];
 // One arithmetic progression, or all integers for m = 1: where does it hold at each end?
 const ends=(m,r)=>{
  const first=x=>x+(((r-x)%m)+m)%m,hiFrom=first(p.to),loFrom=first(p.from-m+1n),ray=(x,d)=>{for(let i=0n;i<P;i++)if(!ok(x+d*m*i))return false;return true};
  const up=ray(hiFrom,1n),down=ray(loFrom,-1n);let lo=hiFrom,hi=loFrom;
  if(up)while(lo-m>=loFrom&&ok(lo-m))lo-=m;
  if(down)while(hi+m<=hiFrom&&ok(hi+m))hi+=m;
  if(up&&down&&lo<=loFrom)return [[null,null]];
  return [...(down?[[null,hi]]:[]),...(up?[[lo,null]]:[])];
 };
 const has=(m,r,[lo,hi])=>a=>(((a-r)%m)+m)%m===0n&&(lo===null||a>=lo)&&(hi===null||a<=hi);
 const real=t=>{for(let a=p.from-2n*P;a<=p.to+2n*P;a++)if(t(a)&&is(a)&&!covered.some(c=>c(a)))return true;return false};
 for(let m=1n;m<=P;m++)if(P%m===0n){
  const groups=new Map();
  for(let r=0n;r<m;r++)for(const e of ends(m,r)){const t=has(m,r,e);if(real(t)){covered.push(t);const k=e[0]===null&&e[1]===null?'all':e[0]===null?'down':'up',g=groups.get(k)||[];g.push([r,e]);groups.set(k,g)}}
  for(const g of groups.values()){
   // Remainders with nearly the same start are written with one start.
   const los=g.map(x=>x[1][0]),his=g.map(x=>x[1][1]),lo=los[0]===null?null:los.reduce((a,b)=>a<b?a:b),hi=his[0]===null?null:his.reduce((a,b)=>a>b?a:b);
   const rs=g.map(x=>x[0]),all=g.every(([r])=>{const t=has(m,r,[lo,hi]);for(let a=p.from-2n*P;a<=p.to+2n*P;a++)if(t(a)&&!ok(a))return false;return true});
   if(all)out.push({m,rs,lo,hi});else for(const [r,[lo,hi]] of g)out.push({m,rs:[r],lo,hi});
  }
 }
 const left=[];for(let a=p.from-P;a<=p.to+P;a++)if(is(a)&&!covered.some(c=>c(a)))left.push(a);
 return {rays:out,left};
}
return {predict,describe,limits};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Prediction;
