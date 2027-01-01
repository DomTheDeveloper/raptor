/* Closed forms for admitted integer reductions. The source checker still sees
   the original loops and calls. No runtime sampling or code execution here. */
'use strict';
const keep=Symbol('keep checked loop');
function need(b){if(!b)throw keep}
function plain(e,k,keys){
 need(e?.k===k&&Object.keys(e).every(x=>x==='k'||x==='line'||keys.includes(x)||e[x]===undefined));
}
function variable(e,name){plain(e,'name',['name']);need(e.name===name)}
function number(e){plain(e,'num',['v']);return e.v}
function binary(e,op){plain(e,'binary',['op','a','b']);need(e.op===op)}
function scalar(f,predicate=false){
 need(f&&f.mode==='finite'&&!f.service&&!f.externalIO&&!f.resources&&!f.fields&&!f.maybe&&!f.deep&&
      !f.unit&&!f.risky&&!f.when&&!f.gives&&!f.failures?.length&&!f.handled?.length&&!f.pacts?.length&&
      !f.customPolicy&&!f.requires.length&&!f.assertions.length&&f.type==='int'&&
      (predicate?f.bool&&f.returns?.declaration==='bool':f.returns?.declaration==='int'&&!f.returns.domain)&&!f.returns.num&&!f.returns.nonzero&&
      f.params.every(p=>p.type==='int'&&!p.num&&!p.changed&&!p.cells&&!p.record));
}
const maxDegree=8;
const powers=new Map();
// In the falling factorial basis, summing choose(i,j) gives choose(n,j+1).
// Clear denominators, then check P(0)=0 and the polynomial first difference.
// The difference has degree at most k, so k+1 consecutive values suffice.
function powerSum(k){
 if(powers.has(k))return powers.get(k);
 const d=k+1;
 let den=1n;
 for(let j=2;j<=d;j++)den*=BigInt(j);
 let row=Array.from({length:d},(_,i)=>BigInt(i)**BigInt(k)),basis=[1n],scale=den;
 const p=Array(d+1).fill(0n);
 for(let j=0;j<d;j++){
  scale/=BigInt(j+1);
  basis=[...basis,0n].map((v,i)=>(basis[i-1]||0n)-BigInt(j)*v);
  basis.forEach((v,i)=>p[i]+=row[0]*scale*v);
  row=row.slice(1).map((v,i)=>v-row[i]);
 }
 function gcd(x,y){while(y)[x,y]=[y,x%y];return x<0n?-x:x}
 const g=p.reduce(gcd,den);
 const co=p.map(v=>v/g);
 den/=g;
 const at=n=>co.reduceRight((acc,c)=>acc*n+c,0n);
 need(at(0n)===0n);
 for(let i=0n;i<d;i++)need(at(i+1n)-at(i)===den*i**BigInt(k));
 const result={co,den};powers.set(k,result);return result;
}

function plan(f,defs){
 scalar(f);
 const ret=f.body.at(-1),loop=f.body.at(-2);
 plain(ret,'return',['e']);
 need(['for','while'].includes(loop?.k));
 const line=loop.line;
 let work=0;
 const num=v=>{need(v>-(1n<<4096n)&&v<(1n<<4096n));return {k:'num',v,line}};
 const zero=num(0n),one=num(1n);
 function bin(op,a,b){
  need(++work<=4096);
  if(op==='/')need(b.k==='num'&&b.v>0n);
  if(a.k==='num'&&b.k==='num'){
   const x=a.v,y=b.v;
   return num(op==='+'?x+y:op==='-'?x-y:op==='*'?x*y:x/y);
  }
  if(op==='*'&&(a.v===0n||b.v===0n))return zero;
  if(op==='*'&&a.v===1n||op==='+'&&a.v===0n)return b;
  if((op==='*'||op==='/')&&b.v===1n||(op==='+'||op==='-')&&b.v===0n)return a;
  return {k:'binary',op,a,b,line};
 }
 const add=(a,b)=>bin('+',a,b),mul=(a,b)=>bin('*',a,b),sub=(a,b)=>bin('-',a,b);
 const div=(a,d)=>bin('/',a,num(d));
 const count=(span,step)=>{
  if(span.k==='num')return num(span.v<=0n?0n:(span.v+step-1n)/step);
  const positive=span.k==='call'&&span.name==='max'?span:{k:'call',name:'max',args:[zero,span],line};
  return div(add(positive,num(step-1n)),step);
 };
 // Dense polynomials in the trip number, with invariant integer expressions
 // as coefficients. No environment contains the accumulator or mutable cells.
 function combine(op,a,b){
  if(op!=='*')return Array.from({length:Math.max(a.length,b.length)},(_,i)=>bin(op,a[i]||zero,b[i]||zero));
  need(a.length+b.length-2<=maxDegree);
  const out=Array(a.length+b.length-1).fill(zero);
  a.forEach((x,i)=>b.forEach((y,j)=>out[i+j]=add(out[i+j],mul(x,y))));
  return out;
 }
 function inline(e,env,depth,predicate=false){
  plain(e,'call',['name','args','fits']);need(!e.fits?.some(Boolean));
  const g=defs.get(e.name);
  scalar(g,predicate);
  need(g.params.every(p=>p.declaration==='int'&&!p.domain&&!p.nonzero)&&
       g.params.length===e.args.length&&g.body.length===1);
  const local=new Map(g.params.map((p,i)=>[p.name,poly(e.args[i],env,depth+1)]));
  return [g.body[0],local];
 }
 function poly(e,env,depth=0){
  need(++work<=4096&&depth<64);
  const read=x=>poly(x,env,depth+1);
  switch(e?.k){
   case 'num':return [num(number(e))];
   case 'name':variable(e,e.name);need(env.has(e.name));return env.get(e.name);
   case 'binary':
    binary(e,e.op);need(['+','-','*'].includes(e.op));
    return combine(e.op,read(e.a),read(e.b));
   case 'call':{
    const [body,local]=inline(e,env,depth);
    plain(body,'return',['e']);
    return poly(body.e,local,depth+1);
   }
   default:throw keep;
  }
 }
 const env=new Map(f.params.map(p=>[p.name,[{k:'name',name:p.name,line}]]));
 const fresh=name=>need(!env.has(name));
 function binding(s,kind){
  plain(s,kind,['name','type','declaration','inferred','e',...(kind==='var'?['counts']:[])]);
  need(s.type==='int'&&(!s.declaration||s.declaration==='int'));
  fresh(s.name);
 }
 function bind(s){
  binding(s,'let');
  env.set(s.name,poly(s.e,env));
 }
 const prefix=f.body.slice(0,-2);
 const index=loop.k==='while'?prefix.pop():null;
 const seed=prefix.pop();
 prefix.forEach(bind);
 binding(seed,'var');need(!seed.counts);
 const outer=new Map(env);
 const initial=poly(seed.e,env)[0];
 let n,body=loop.body;
 if(loop.k==='for'){
  plain(loop,'for',['name','start','count','body']);
  need(Number.isSafeInteger(loop.count)&&loop.count>=0&&typeof loop.start==='bigint');
  fresh(loop.name);need(loop.name!==seed.name);
  n=num(BigInt(loop.count));
  env.set(loop.name,[num(loop.start),one]);
 }else{
  plain(loop,'while',['e','counter','body']);
  binding(index,'var');
  const name=index.name;
  need(index.counts&&name!==seed.name&&loop.counter?.name===name);
  const test=loop.e,up=test?.op==='<',advance=body.at(-1);
  binary(test,up?'<':'>');variable(test.a,name);
  plain(advance,'set',['name','e']);need(advance.name===name);
  binary(advance.e,up?'+':'-');variable(advance.e.a,name);
  const step=number(advance.e.b);need(step>0n);
  const start=poly(index.e,env)[0],stop=poly(test.b,env)[0];
  n=count(up?sub(stop,start):sub(start,stop),step);
  env.set(name,[start,num(up?step:-step)]);
  body=body.slice(0,-1);
 }
 // A divisibility filter on an affine index selects either no trips or
 // one residue class. Its complement is the whole sum minus that class.
 const lets=()=>{
  while(body[0]?.k==='let'){
   need(body[0].name!==seed.name);
   bind(body[0]);body=body.slice(1);
  }
 };
 lets();
 let filter;
 if(body[0]?.k==='if'){
  const s=body[0];
  plain(s,'if',['e','yes','no']);
  need(body.length===1&&!s.no.length);
  let test=s.e,scope=env;
  if(test.op==='!='&&test.a?.k==='call'){
   binary(test,'!=');need(number(test.b)===0n);
   const [branch,local]=inline(test.a,env,0,true);
   plain(branch,'if',['e','yes','no']);
   for(const [arm,v] of [[branch.yes,1n],[branch.no,0n]]){
    need(arm.length===1);
    plain(arm[0],'return',['e']);need(number(arm[0].e)===v);
   }
   test=branch.e;scope=local;
  }
  if(['>','>=','<','<='].includes(test.op)){
   // Normalize the test to z + slope*t > 0. The selected trips are
   // either a suffix or the complement of one, even on descending ranges.
   binary(test,test.op);
   const p=combine('-',poly(test.a,scope),poly(test.b,scope));
   need(p.length===2);
   const dir=test.op.startsWith('>')?1n:-1n;
   const z=number(p[0])*dir+(test.op.endsWith('=')?1n:0n);
   const slope=number(p[1])*dir;need(slope!==0n);
   const first=slope>0n?(z>0n?0n:(-z)/slope+1n):(z<=0n?0n:(z-1n)/(-slope)+1n);
   filter={first,period:1n,invert:slope<0n};
  }else{
   const invert=test.op==='!=';
   binary(test,invert?'!=':'==');need(number(test.b)===0n);
   binary(test.a,'%');
   const m=number(test.a.b),p=poly(test.a.a,scope);
   need(m>0n&&m<=128n&&p.length===2);
   const a=number(p[0]),b=number(p[1]);
   let period=1n,first=0n;
   while((period*b)%m!==0n)period++;
   while(first<period&&(a+first*b)%m!==0n)first++;
   filter={first,period,invert,empty:first===period};
  }
  body=s.yes;
  lets();
 }
 need(body.length===1);
 const set=body[0];
 plain(set,'set',['name','e']);need(set.name===seed.name);
 const sign=set.e?.op;
 need(sign==='+'||sign==='-');
 binary(set.e,sign);variable(set.e.a,seed.name);
 const term=poly(set.e.b,env);
 function sum(p,trips){
  let result=zero;
  for(const [k,c] of p.entries()){
   if(c.v===0n)continue;
   const {co,den}=powerSum(k);
   const value=co.reduceRight((acc,a)=>add(mul(acc,trips),num(a)),zero);
   result=add(result,mul(c,div(value,den)));
  }
  return result;
 }
 let reduced;
 if(filter){
  const {first,period,invert}=filter;
  let selected=zero;
  if(!filter.empty){
   const t=[num(first),num(period)];
   const shifted=term.reduceRight((a,c)=>combine('+',combine('*',a,t),[c]),[]);
   selected=sum(shifted,count(sub(n,num(first)),period));
  }
  reduced=invert?sub(sum(term,n),selected):selected;
 }else reduced=sum(term,n);
 outer.set(seed.name,[bin(sign,initial,reduced)]);
 const e=poly(ret.e,outer)[0];
 // Bound the expanded tree even when a chain of lets shared subexpressions.
 let nodes=0;
 function visit(x,depth){
  need(depth<=40&&++nodes<=256);
  for(const child of x.args||[x.a,x.b])if(child)visit(child,depth+1);
 }
 visit(e,0);
 return {line,e,degree:term.length-1,ret};
}

function optimize(fns){
 const folded=new Set();
 if(fns.some(f=>f.service))return folded;
 const defs=new Map(fns.map(f=>[f.name,f]));
 const plans=[];
 for(const f of fns){
  if(f.body.length<3)continue;
  try{plans.push([f,plan(f,defs)])}catch(e){if(e!==keep)throw e}
 }
 for(const [f,{line,e,degree,ret}] of plans){
  f.body=[{...ret,e}];f.rangeSum=true;
  f.proofs.push('Optimization · Line '+line+' · Eliminated a degree '+degree+' integer range sum by checked finite differences'+(e.k==='num'?' (constant result).':'.'));
  folded.add(f);
 }
 return folded;
}
// A single entry guard can replace all intermediate overflow checks when
// the only free input is max(0,n). Re-read the final IR so a subsequent
// transformation cannot leave stale bounds. Every subexpression gets a
// monotone bound on its magnitude for 0 <= max(0,n) <= cap.
function word(f,env,line,lit){
 if(!f.rangeSum||f.params.length!==1||f.body.length!==1)return false;
 const p=f.params[0],v=env.get(p.name),max=(1n<<63n)-1n;
 if(!v||v.hi>max)return false;
 try{
  scalar(f);
  plain(f.body[0],'return',['e']);
  let used=false;
  const bounds=[];
  function lower(e){
   if(e.k==='num'){
    const x=number(e);need(x>=-max&&x<=max);
    return {text:lit(x),bound:()=>x<0n?-x:x};
   }
   if(e.k==='call'){
    plain(e,'call',['name','args']);
    need(e.name==='max'&&e.args.length===2&&number(e.args[0])===0n);
    if(e.args[1].k!=='name'){
     const inner=lower(e.args[1]);
     return {text:'std::max<int64_t>(0, '+inner.text+')',bound:inner.bound};
    }
    variable(e.args[1],p.name);used=true;
    return {text:'rangeCount',bound:n=>n};
   }
   const op=e.op;
   binary(e,op);need(['+','-','*','/'].includes(op));
   const a=lower(e.a),b=lower(e.b);
   if(op==='/')need(number(e.b)>0n);
   const bound=op==='*'?n=>a.bound(n)*b.bound(n):op==='/'?n=>a.bound(n)/b.bound(n):n=>a.bound(n)+b.bound(n);
   bounds.push(bound);
   return {text:'('+a.text+' '+op+' '+b.text+')',bound};
  }
  const {text}=lower(f.body[0].e);need(used);
  const safe=n=>bounds.every(b=>b(n)<=max);
  let lo=0n,hi=max;
  need(safe(lo));
  while(lo<hi){
   const mid=(lo+hi+1n)/2n;
   if(safe(mid))lo=mid;else hi=mid-1n;
  }
  need(lo>0n);
  line('// Range sum with bounded signed intermediates.');
  if(lo<v.hi)line('if ('+v.id+' > '+lit(lo)+') return false;');
  line('const int64_t rangeCount = std::max<int64_t>(0, '+v.id+');');
  line('const int64_t foldResult = '+text+';');
  return true;
 }catch(e){if(e!==keep)throw e;return false}
}
module.exports={optimize,word};
