/* A policy is a pure Raptor expression on the exact result and its endpoints.
   Bind the result once. Its normal branch keeps it, and the ordinary checker
   must prove the replacement fits on every reachable overflow path. */
const RaptorPolicies=(()=>{
'use strict';
const operations=new Set(['+','-','*','/','%']);
const comparisons=new Set(['==','!=','<','>','<=','>=']);
// Match by expression, never by the name a user chose.
const width=['+',['-','hi','lo'],1n];
const cycle=['+','lo',['%',['+',['%',['-','x','lo'],width],width],width]];
const equal=(a,b)=>a===b||Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&b.every((v,i)=>equal(a[i],v));
function specialize(e){
 if(e==='x')return 'fit';
 if(equal(e,['int','x']))return 'unlim';
 if(equal(e,cycle))return 'wrap';
 if(equal(e,['min','hi',['max','lo','x']])||equal(e,['max','lo',['min','hi','x']]))return 'clamp';
 return null;
}
function read(r,body,fail){
 r.need('policy');
 const name=r.name();r.need('(');
 const params=[r.name()];r.need(',');params.push(r.name());r.need(',');params.push(r.name());r.need(')');
 if(new Set(params).size!==3)fail('Duplicate',r.line,'A policy needs three distinct parameter names.');
 if(r.take(':')){
  r.end();
  if(!body||body.indent!==1||!body.take('return'))r.bad('A policy body has one indented return expression.');
  r=body;
 }else r.need('=');
 const line=r.line;
 const bad=why=>fail('Policy',line,why);
 let nodes=0;
 function pure(e,test=false,depth=0){
  if(++nodes>128||depth>32)fail('Budget',line,'Policy expression is too large.');
  const val=a=>pure(a,false,depth+1),cond=a=>pure(a,true,depth+1);
  if(test){
   if(e.k==='binary'&&comparisons.has(e.op))return [e.op,val(e.a),val(e.b)];
   if(e.k==='logic'&&['and','or'].includes(e.op))return [e.op,cond(e.a),cond(e.b)];
   bad('A policy condition must compare integers.');
  }
  if(e.k==='num'&&!e.num&&e.v.toString().length<=4096)return e.v;
  if(e.k==='name'&&params.includes(e.name))return ['x','lo','hi'][params.indexOf(e.name)];
  if(e.k==='binary'&&operations.has(e.op))return [e.op,val(e.a),val(e.b)];
  if(e.k==='call'&&!e.names&&['min','max'].includes(e.name)&&e.args.length===2)
   return [e.name,val(e.args[0]),val(e.args[1])];
  if(e.k==='ternary')return ['if',cond(e.c),val(e.a),val(e.b)];
  if(!depth&&e.k==='cast'&&!e.domain&&e.declaration==='int'&&e.a.k==='name'&&e.a.name===params[0])return ['int','x'];
  bad('Use the three policy inputs, integer constants, arithmetic, min, max or a conditional. A policy must be pure.');
 }
 const tree=pure(r.expr());r.end();
 return {name,line,tree,nodes,how:specialize(tree)};
}
// Keep the calculation in a single binding, even for a constant fallback.
// The operation may itself have an effect or a checked error.
function inline(policy,raw,T,r,id){
 const {lo,hi}=T,line=raw.line,name='$policy'+id;
 const num=v=>({k:'num',line,v}),ref=()=>({k:'name',line,name});
 const binary=(op,a,b)=>({k:op==='and'||op==='or'?'logic':'binary',line,op,a,b});
 const choose=(c,a,b)=>({k:'ternary',line,c,a,b});
 function emit(t){
  if(typeof t==='bigint')return num(t);
  if(t==='lo'||t==='hi')return num(T[t]);
  if(t==='x')return ref();
  const [op,x,y,z]=t;
  if(op==='if')return choose(emit(x),emit(y),emit(z));
  if(op==='min'||op==='max')return {k:'call',name:op,args:[emit(x),emit(y)],line};
  return binary(op,emit(x),emit(y));
 }
 const low=r[0]===null||r[0]<lo,high=r[1]===null||r[1]>hi;
 const fitsLow=binary('>=',ref(),num(lo)),fitsHigh=binary('<=',ref(),num(hi));
 const fits=low&&high?binary('and',fitsLow,fitsHigh):low?fitsLow:fitsHigh;
 const fallback=emit(policy.tree);
 const outside=r[1]!==null&&r[1]<lo||r[0]!==null&&r[0]>hi;
 // For a difference of plain operands, test the sign directly on the
 // inputs. Keep the single result binding for both paths. This form lets
 // native compilers vectorize the comparison at the inputs' width.
 const plain=v=>v.k==='name'||v.k==='num';
 const difference=raw.k==='binary'&&raw.op==='-'&&!raw.wraps&&!raw.within&&plain(raw.a)&&plain(raw.b);
 let e;
 if(outside)e=fallback;
 else if(difference&&low&&!high&&lo===0n)e=choose(binary('<',{...raw.a},{...raw.b}),fallback,ref());
 else if(difference&&!low&&high&&hi===0n)e=choose(binary('>',{...raw.a},{...raw.b}),fallback,ref());
 else e=choose(fits,ref(),fallback);
 return {k:'do',kind:'int',line,policyBinding:true,body:[{k:'let',type:'int',line,name,e:raw}],
  e:{k:'fit',line,domain:[lo,hi],declaration:T.say,a:e}};
}
return {read,inline};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=RaptorPolicies;
