// Prove a postcondition with integer interval facts or a symbolic linear
// identity. Each quotient introduces a fresh remainder with the dividend's
// sign. Ignoring correlations between remainders is conservative.
const Contracts=(()=>{
'use strict';
const integer=(v=0n)=>({value:v,den:1n,terms:new Map()});
const atom=(key,bounds)=>({value:0n,den:1n,terms:new Map([[key,{a:1n,...bounds}]])});
function scale(x,k){
 if(!k)return integer();
 const terms=new Map();
 for(const [key,t] of x.terms)terms.set(key,{...t,a:t.a*k});
 return {value:x.value*k,den:x.den,terms};
}
function add(a,b){
 const x=scale(a,b.den),y=scale(b,a.den);
 const terms=new Map(x.terms);
 for(const [key,t] of y.terms){
  const c=(terms.get(key)?.a??0n)+t.a;
  if(c)terms.set(key,{...t,a:c});else terms.delete(key);
 }
 return {value:x.value+y.value,den:a.den*b.den,terms};
}
function range(x){
 let lo=x.value,hi=x.value;
 for(const t of x.terms.values()){
  const l=t.a>0n?t.lo:t.hi,h=t.a>0n?t.hi:t.lo;
  lo=l===null||lo===null?null:lo+l*t.a;
  hi=h===null||hi===null?null:hi+h*t.a;
 }
 // The represented expression is integer valued. Use ceil and floor division.
 return {lo:lo===null?null:(lo>0n?lo+x.den-1n:lo)/x.den,
         hi:hi===null?null:(hi<0n?hi-x.den+1n:hi)/x.den};
}
function holds(a,op){
 const {lo:l,hi:h}=a;
 switch(op){
  case '>':return l!==null&&l>0n;
  case '>=':return l!==null&&l>=0n;
  case '<':return h!==null&&h<0n;
  case '<=':return h!==null&&h<=0n;
  case '==':return l===0n&&h===0n;
  case '!=':return (l!==null&&l>0n)||(h!==null&&h<0n);
 }
 return false;
}
function linear(e,vars){
 if(e.k==='name')return vars.get(e.name);
 if(length(e))return vars.get(length(e));
 if(e.k==='num')return integer(e.v);
 if(e.k!=='binary')return;
 const a=linear(e.a,vars),b=linear(e.b,vars);
 if(!a||!b)return;
 const constant=x=>x.terms.size===0&&x.value%x.den===0n?x.value/x.den:null;
 const x=constant(a),y=constant(b);
 if(e.op==='+')return add(a,b);
 if(e.op==='-')return add(a,scale(b,-1n));
 if(e.op==='*')return x!==null?scale(b,x):y!==null?scale(a,y):undefined;
 if((e.op==='/'||e.op==='%')&&y!==null&&y!==0n){
  const m=(y<0n?-y:y)-1n,r=range(a);
  const rem=atom(Symbol(),{lo:r.lo!==null&&r.lo>=0n?0n:-m,hi:r.hi!==null&&r.hi<=0n?0n:m});
  if(e.op==='%')return rem;
  let q=add(a,scale(rem,-1n));
  if(y<0n)q=scale(q,-1n);
  q.den*=y<0n?-y:y;
  return q;
 }
}
const length=e=>e.k==='call'&&e.name==='len'&&e.args.length===1&&e.args[0].k==='name'?'len('+e.args[0].name+')':null;
function hasOnlyArithmetic(e){
 return e.k==='num'||e.k==='name'||length(e)||(e.k==='binary'&&['+','-','*','/','%'].includes(e.op)&&hasOnlyArithmetic(e.a)&&hasOnlyArithmetic(e.b));
}
// Only finite, pure single-expression bodies are evaluated for counterexamples.
// A search may disprove a contract. No number of successful samples proves it.
function witnesses(f,assertion,decl,vm,fail){
 if(f.params.some(p=>p.type!=='int')||f.body.length!==1||f.body[0].k!=='return'||!(f.fields?f.body[0].e.args.every(hasOnlyArithmetic):hasOnlyArithmetic(f.body[0].e)))return;
 const choices=f.params.map(p=>{
  const {lo,hi,nz}=decl(p);
  return [...new Set([0n,1n,-1n,2n,-2n,11n,12n,13n,lo,hi,lo===null?null:lo+1n,hi===null?null:hi-1n])]
    .filter(n=>n!==null&&(!nz||n!==0n)&&(lo===null||n>=lo)&&(hi===null||n<=hi));
 });
 const args=[];
 let remaining=128;
 function run(i){
  if(!remaining)return;
  if(i!==choices.length){
   for(const n of choices[i]){args[i]=n;run(i+1);if(!remaining)break}
   return;
  }
  remaining--;
  const answer=vm.execute([f],args);
  if(!answer.ok)return;
  const env=new Map(f.params.map((p,j)=>[p.name,integer(args[j])]));
  if(f.fields)f.fields.forEach((x,i)=>env.set('result.'+x.name,integer(answer.value[i])));
  else env.set('result',integer(answer.value));
  const concrete=e=>{
   if(e.k==='num')return e.v;
   if(e.k==='name')return env.get(e.name).value;
   const a=concrete(e.a),b=concrete(e.b);
   switch(e.op){case '+':return a+b;case '-':return a-b;case '*':return a*b;case '/':return a/b;case '%':return a%b}
  };
  const {a,b,op}=assertion.e,l=concrete(a),r=concrete(b);
  if(!holds({lo:l-r,hi:l-r},op)){
   const names=f.params.map((p,j)=>p.name+' = '+args[j]).join(', ');
   fail('Counterexample',assertion.line,(names?names+' gives ':'')+(f.fields?f.fields.map((x,i)=>'result.'+x.name+' = '+answer.value[i]).join(', '):'result = '+answer.value)+'. The comparison '+l+' '+op+' '+r+' is false.');
  }
 }
 run(0);
}
function prove(f,decl,math,vm,fail,related=()=>false){
 if(!f.assertions?.length)return;
 if(f.mode==='forever'||f.unit||f.maybe||f.params.some(p=>p.name==='result'||p.name.startsWith('result.')))
  fail('Postcondition',f.line,'Use a function that returns one integer or an array and leave result available for it.');
 // Of an array only the length can be used: len(xs).
 const ranges=f.params.filter(p=>!p.out).map(p=>{if(p.type==='int')return [p.name,decl(p)];const {exact,cap}=decl(p),n=exact??cap;return ['len('+p.name+')',{lo:exact!=null?BigInt(exact):0n,hi:n==null?null:BigInt(n)}]});
 const facts=new Map(ranges),vars=new Map(ranges.map(([n,r])=>[n,atom(n,r)]));
 const single=f.body.length===1&&f.body[0].k==='return';
 const results=f.fields?f.fields.map((x,i)=>['result.'+x.name,f.outputs[i],e=>e.args[i]]):[['result',f.output,e=>e]];
 const forms=results.map(([,,part])=>single?linear(part(f.body[0].e),vars):null);
 results.forEach(([name,range],i)=>{facts.set(name,range);vars.set(name,forms[i]||atom(name,range))});
 for(const s of f.assertions){
  const {a,b,op}=s.e;
  if(s.e.k!=='binary'||!['<','<=','>','>=','==','!='].includes(op)||!hasOnlyArithmetic(a)||!hasOnlyArithmetic(b))
   fail('Postcondition',s.line,'Compare arithmetic expressions over parameters and result.');
  let usesResult=false;
  function bounds(e){
   if(e.k==='num')return {lo:e.v,hi:e.v,nz:e.v!==0n};
   if(length(e)&&facts.has(length(e)))return facts.get(length(e));
   if(e.k==='name'){
    if(!facts.has(e.name))fail('Name',s.line,f.params.some(p=>p.name===e.name)?'Only the length of an array can be used here: len('+e.name+').':'Unknown contract name '+e.name+'.');
    if(e.name==='result'||e.name.startsWith('result.'))usesResult=true;
    return facts.get(e.name);
   }
   const v=math(bounds(e.a),bounds(e.b),e.op,s.line);
   if(v.errs?.length)fail('Postcondition',s.line,'The contract itself must be safe to evaluate.');
   return v;
  }
  const interval=math(bounds(a),bounds(b),'-',s.line);
  if(!usesResult)fail('Postcondition',s.line,'An output requirement must mention result.');
  if(holds(interval,op)||(op==='!='&&interval.nz)){
   f.proofs.push('Line '+s.line+' · Output contract proved from value ranges.');
   continue;
  }
  const left=linear(a,vars),right=linear(b,vars);
  if(left&&right){
   const v=range(add(left,scale(right,-1n)));
   if(holds(v,op)){
    f.proofs.push('Line '+s.line+' · Output contract proved. Left minus right lies in ['+(v.lo??'−∞')+', '+(v.hi??'+∞')+'] after cancellation and remainder bounds.');
    continue;
   }
  }
  if(related(s)){
   f.proofs.push('Line '+s.line+' · Output contract proved on every path from relations between variables.');
   continue;
  }
  witnesses(f,s,decl,vm,fail);
  fail('Unproved',s.line,'The compiler cannot prove this result for every legal input. No code was emitted.');
 }
}
return {prove};
})();
if(typeof module!=='undefined')module.exports=Contracts;
