/* Optional integer inverses. Derive a closed form once, then send ordinary
   Raptor functions through the same type, effect and error checks as source. */
'use strict';
const ident=t=>typeof t==='string'&&/^[A-Za-z_]\w*$/.test(t);
const declaration=r=>!r.indent&&r.tok[1]==='='&&r.tok[2]==='inverse'&&r.tok[3]==='(';
const literal=n=>n<0n?['-',String(-n)]:[String(n)];

// A tiny exact polynomial parser. Keep the quadratic coefficient only to
// diagnose real collisions. A failed derivation is no evidence of a collision.
function affine(tokens,x,name,line,fail){
 const unknown=()=>fail('InverseUnknown',line,'Cannot prove an inverse for '+name+'. Use a single expression a*x + b with integer literals and a nonzero slope.');
 const collision=(u,v,y)=>fail('NotInjective',line,name+' maps both '+u+' and '+v+' to '+y+'. An inverse cannot recover which input was used.');
 const budget=()=>fail('Budget',line,'The inverse expression exceeds the compiler budget.');
 if(tokens.length>256)budget();
 const bounded=p=>{
  if(p.some(n=>n.toString().length>4096))budget();
  return p;
 };
 // Only claim loss for the complete expression, never a subexpression.
 if(tokens.length===3&&tokens[0]===x&&/^\d+$/.test(tokens[2])){
  if(tokens[2].length>4096)budget();
  const k=BigInt(tokens[2]);
  if(tokens[1]==='/'&&k>1n)collision(0n,1n,0n);
  if(tokens[1]==='%'&&k>0n)collision(0n,k,0n);
 }
 let pos=0;
 // Coefficients are ordered by degree. Reject cubic and quartic terms.
 function multiply([b,a,q],[d,c,r]){
  if(q*r!==0n||q*c+a*r!==0n)unknown();
  return bounded([b*d,a*d+b*c,q*d+a*c+b*r]);
 }
 function factor(){
  const t=tokens[pos++];
  if(t==='-')return factor().map(n=>-n);
  let p;
  if(t===x)p=[0n,1n,0n];
  else if(/^\d+$/.test(t)){
   if(t.length>4096)budget();
   p=[BigInt(t),0n,0n];
  }else if(t==='('){
   p=sum();
   if(tokens[pos++]!==')')unknown();
  }else unknown();
  if(tokens[pos]==='**'&&tokens[pos+1]==='2'){
   pos+=2;
   p=multiply(p,p);
  }
  return p;
 }
 function product(){
  let p=factor();
  while(tokens[pos]==='*'){pos++;p=multiply(p,factor())}
  return p;
 }
 function sum(){
  let p=product();
  while(tokens[pos]==='+'||tokens[pos]==='-'){
   const sign=tokens[pos++]==='+'?1n:-1n,r=product();
   p=bounded(p.map((n,i)=>n+sign*r[i]));
  }
  return p;
 }
 const [b,a,q]=sum();
 if(pos!==tokens.length)unknown();
 if(q){
  // f(u) - f(v) = (u-v) * (q*(u+v)+a).
  if(a%q===0n){
   if(a===0n)collision(-1n,1n,q+b);
   collision(0n,-a/q,b);
  }
  unknown();
 }
 if(!a)collision(0n,1n,b);
 return {a,b};
}

function prepare(rows,fail){
 if(!rows.some(declaration))return rows;
 const used=new Set(rows.flatMap(r=>r.tok)),defs=new Map(),names=new Set();
 function fresh(prefix){
  let name=prefix,i=0;
  while(used.has(name))name=prefix+(++i);
  return name;
 }
 const value=fresh('_inverse_value'),diff=fresh('_inverse_delta');
 for(const [i,r] of rows.entries()){
  if(r.indent)continue;
  const t=r.tok,k=t.indexOf('def');
  if(t[0]==='from'&&t[1]==='rust'){
   for(let j=3;j<t.length;j++)if(t[j]==='as'||t[j]==='const')names.add(t[j+1]);
  }
  const name=k>=0?t[k+1]:['type','object','record','const','policy'].includes(t[0])?t[1]:null;
  if(!name)continue;
  if(names.has(name))fail('Duplicate',r.line,'Repeated declaration of '+name+'.');
  names.add(name);
  if(k>=0)defs.set(name,i);
 }
 const out=rows.slice();
 for(const [i,r] of rows.entries()){
  if(!declaration(r))continue;
  const {tok:t,line}=r,alias=t[0],name=t[4];
  if(t.length!==6||t[5]!==')'||!ident(name)||!ident(alias)||rows[i+1]?.indent)
   fail('Syntax',line,'Write frame = inverse(offset) at the top level, with no body.');
  if(names.has('inverse')||alias==='inverse')fail('Syntax',line,'The name inverse is ambiguous. Rename the declaration.');
  if(names.has(alias))fail('Duplicate',line,alias+' is already declared.');
  names.add(alias);
  const j=defs.get(name);
  if(j===undefined||j>=i)fail('InverseUnknown',line,'Define '+name+' before requesting its inverse.');
  const head=rows[j],body=rows[j+1];
  const header=/^(?:pure )?def \w+ \( ([A-Za-z_]\w*)(?: : int)? \)(?: -> int)? :$/.exec(head.tok.join(' '));
  if(!header||body?.indent!==1||body.tok[0]!=='return'||rows[j+2]?.indent)
   fail('InverseUnknown',line,'An inverse needs a pure function of one plain int with one return expression. Policies, effects and extra statements are unsupported.');
  const x=header[1],{a,b}=affine(body.tok.slice(1),x,name,line,fail);
  // An implicit identity function must stay integer even if called with a bool.
  out[j]={...head,tok:[...(head.tok[0]==='pure'?['pure']:[]),'def',name,'(',x,':','int',')','->','int',':']};
  const row=(indent,...tok)=>({line,indent,tok});
  const delta=b===0n?[value]:['(',value,'-',...literal(b),')'];
  const partial=a!==1n&&a!==-1n;
  const result=partial?['Result','[','int',']']:['int'];
  const generated=[row(0,'def',alias,'(',value,':','int',')','->',...result,':')];
  if(partial){
   const tag=names.has('NotFound')?'NotFoundError':'NotFound';
   if(names.has(tag))fail('Syntax',line,'The inverse needs an unshadowed NotFound error name.');
   const dividend=b===0n?value:diff;
   if(b!==0n)generated.push(row(1,'let',diff,'=',...delta));
   generated.push(row(1,'if',dividend,'%',...literal(a),'!=','0',':'),
     row(2,'return','error','(',tag,')'),
     row(1,'return',dividend,'/',...literal(a)));
  }else generated.push(row(1,'return',...(a===1n?[]:['-']),...delta));
  out[i]=generated;
 }
 return out.flat();
}

function expand(rows,state,fail){
 return prepare(rows,fail);
}
module.exports={expand};
