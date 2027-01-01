/* After admission only. Propose a smaller polynomial and replay its identity
   independently on a complete interpolation grid. No tests on random points.
   Skipping an expression leaves the checked program intact. */
'use strict';
const skip=Symbol('keep original');
const need=b=>{if(!b)throw skip};
const literal=(v,line)=>({k:'num',v,line});
const binary=(op,a,b,line)=>({k:'binary',op,a,b,line});
const shape={
 num:new Set(['k','v','line']),
 name:new Set(['k','name','line']),
 binary:new Set(['k','op','a','b','line'])
};
function plain(e){
 need(e&&Object.hasOwn(shape,e.k)&&Object.keys(e).every(k=>shape[e.k].has(k)));
}
const relation=op=>['==','!=','<','<=','>','>='].includes(op);
const limit=1n<<512n;
function small(n){need(n>-limit&&n<limit);return n}
const minus=(a,b,line)=>binary('-',a,b,line);

// A monomial key is a sorted sequence of variable indices, one per factor.
// Coefficients are integers. Only exact division by a nonzero literal is eligible.
function propose(tree){
 const vars=[];
 let work=0,ops=0;
 function put(p,k,v){
  need(++work<=256&&k.length<=12);
  const c=small((p.get(k)||0n)+v);
  if(c)p.set(k,c);else p.delete(k);
  need(p.size<=24);
 }
 function normal(e){
  plain(e);
  if(e.k==='num')return new Map(e.v?[['',small(e.v)]]:[]);
  if(e.k==='name'){
   let i=vars.indexOf(e.name);
   if(i<0)i=vars.push(e.name)-1;
   need(i<6);return new Map([[String(i),1n]]);
  }
  const op=e.op;need(++ops<=48&&['+','-','*','/'].includes(op));
  const a=normal(e.a),b=normal(e.b);
  if(op==='/'){
   need(e.b.k==='num'&&e.b.v!==0n);
   for(const [k,c] of a){need(c%e.b.v===0n);a.set(k,c/e.b.v)}
   return a;
  }
  if(op==='*'){
   const p=new Map();
   for(const [u,x] of a)for(const [v,y] of b)put(p,(u+v).split('').sort().join(''),x*y);
   return p;
  }
  for(const [k,c] of b)put(a,k,op==='+'?c:-c);
  return a;
 }
 const p=normal(tree),line=tree.line;
 // Factor shared coefficients once. This also reduces large temporary values.
 let factor=0n;
 for(const c of p.values()){
  let n=c<0n?-c:c;
  while(n)[factor,n]=[n,factor%n];
 }
 if(!factor||p.size===1&&p.has(''))factor=1n;
 let out=null,used=0;
 const combine=(op,x,y)=>{used++;return binary(op,x,y,line)};
 for(const [key,c] of p){
  let t=null;
  const neg=c<0n,m=(neg?-c:c)/factor;
  if(!key||m!==1n)t=literal(m,line);
  for(const k of key){
   const x={k:'name',name:vars[Number(k)],line};
   t=t?combine('*',t,x):x;
  }
  out=!out&&!neg?t:combine(neg?'-':'+',out||literal(0n,line),t);
 }
 if(factor>1n)out=combine('*',out,literal(factor,line));
 need(used<ops&&used<=8);
 return {expr:out||literal(0n,line),saved:ops-used};
}

// This verifier uses the original trees, not the proposed coefficient map.
// For each variable, determine its degree bound D syntactically. Matching on
// the Cartesian product of 0..D proves equality by repeated interpolation.
// Requiring every division to be exact at every grid point also proves it
// integer-valued on Z^n by the multivariate Newton (binomial) expansion.
function verify(a,b){
 let nodes=0;
 function degrees(e){
  plain(e);need(++nodes<=150);
  if(e.k==='name')return new Map([[e.name,1]]);
  if(e.k==='num'){small(e.v);return new Map()}
  const lhs=degrees(e.a),rhs=degrees(e.b);
  need(['+','-','*','/'].includes(e.op));
  if(e.op==='/')need(e.b.k==='num'&&e.b.v!==0n);
  for(const [v,d] of rhs){
   const k=lhs.get(v)||0;
   lhs.set(v,e.op==='*'?k+d:Math.max(k,d));
  }
  return lhs;
 }
 const dims=[...degrees(minus(a,b,0))];
 const size=dims.reduce((n,[,d])=>n*(1+d),1);
 need(size<=128&&size*nodes<=6000);
 const env=new Map();
 function evalZ(x){
  if(x.k==='num')return x.v;
  if(x.k==='name')return env.get(x.name);
  const l=evalZ(x.a),r=evalZ(x.b);
  if(x.op==='/'){need(l%r===0n);return l/r}
  return small(x.op==='*'?l*r:x.op==='+'?l+r:l-r);
 }
 function walk(i){
  if(i===dims.length){need(evalZ(a)===evalZ(b));return}
  const [v,d]=dims[i];
  for(let j=0;j<=d;j++){env.set(v,BigInt(j));walk(i+1)}
 }
 walk(0);
 return size;
}
function optimize(f){
 if(f.service||f.externalIO||f.resources||f.fields||f.maybe||f.deep||f.type!=='int'||f.params.some(p=>p.type!=='int'||p.num))return;
 let attempts=0;
 function block(body){
  for(const [index,s] of body.entries()){
   if(attempts>=48)return;
   if(s.body)block(s.body);
   if(s.yes){block(s.yes);block(s.no)}
   const e=s.e;
   if(!e||e.k!=='binary'||!['return','set','var','let','if'].includes(s.k))continue;
   if(e.a.k!=='binary'&&e.b.k!=='binary')continue;
   if(s.fit||s.check||s.num||s.path||s.guard||s.wraps)continue;
   attempts++;
   try{
    plain(e);
    const cmp=relation(e.op);
    if(cmp)need(s.k==='if');
    const original=cmp?minus(e.a,e.b,e.line):e;
    const {expr,saved}=propose(original);
    // For a comparison, preserve the difference exactly, hence its sign.
    if(cmp)need(saved>=2);
    const points=verify(original,expr);
    if(cmp&&expr.k==='num'&&s.yes.length===1&&s.no.length===1&&s.yes[0].k==='return'&&s.no[0].k==='return'){
     const n=expr.v;
     const truth={'==':n===0n,'!=':n!==0n,'<':n<0n,'<=':n<=0n,'>':n>0n,'>=':n>=0n};
     body[index]=(truth[e.op]?s.yes:s.no)[0];
    }else s.e=cmp?binary(e.op,expr,literal(0n,e.line),e.line):expr;
    f.proofs.push('Identity · Line '+s.line+' verified on a complete '+points+'-point polynomial grid. Removed '+(saved-(cmp?1:0))+' arithmetic operations.');
   }catch(err){if(err!==skip)throw err}
  }
 }
 block(f.body);
}
module.exports={optimize,verify(a,b){try{return verify(a,b)}catch(e){if(e!==skip)throw e;return false}}};
