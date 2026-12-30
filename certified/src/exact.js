/* Closed exact expressions. No floating-point evaluation, approximate equality,
   or substitution of runtime calls. Each value is a quotient of sparse sums.
   A term is c * sqrt(r) * pi^p * exp(e), with integral c and positive r.
   A single expression may use pi or exponentials, never both. Exponents are
   algebraic quotients and cannot themselves contain exponentials or pi. */
const RaptorExact=(()=>{
'use strict';
const abs=x=>x<0n?-x:x;
function gcd(x,y){while(y)[x,y]=[y,x%y];return x}
function isqrt(x){
 if(x<2n)return x;
 let a=1n<<BigInt((x.toString(2).length+1)>>1);
 for(;;){const b=(a+x/a)>>1n;if(b>=a)return a;a=b}
}
const term=(c,r=1n,p=0,e=null)=>({c,r,p,e});
const unit=[term(1n)];
const integer=n=>({n:n?[term(n)]:[],d:unit});
const one=integer(1n);
const ops={'+':1,'-':1,'*':2,'/':2,'**':4};
const comparisons=['==','!=','<','<=','>','>='];
function context(fail){
 let fuel=60000,line=1;
 const error=(code,text)=>fail(code,line,text);
 const unsupported=why=>error('Unsupported',why);
 const budget=()=>error('Budget','Exact expression exceeded its work or size limit. Split it into smaller expressions.');
 const tick=(cost=1)=>{if((fuel-=cost)<0)budget()};
 const bound=1n<<8192n;
 function check(n){if(abs(n)>=bound)budget();return n}
 // sqrt(a)/sqrt(b) is rational iff both reduced factors are squares.
 function ratio(a,b){
  if(a===b)return [1n,1n];
  const g=gcd(a,b),x=isqrt(a/g),y=isqrt(b/g);
  return x*x*g===a&&y*y*g===b?[x,y,g]:null;
 }
 function same(x,y){
  if(x.p!==y.p)return null;
  if(x.e!==y.e&&(!x.e||!y.e||subtract(x.e,y.e).n.length))return null;
  return ratio(x.r,y.r);
 }
 // Distinct square classes give linearly independent radicals over Q.
 // For exponentials the corresponding fact is Lindemann-Weierstrass.
 function insert(out,t){
  if(!t.c)return;
  check(t.c);check(t.r);if(t.p>64)budget();
  if(t.r!==1n){const k=isqrt(t.r);if(k*k===t.r)t=term(check(t.c*k),1n,t.p,t.e)}
  for(let i=0;i<out.length;i++){
   tick();const u=out[i],pair=same(t,u);if(!pair)continue;
   const [x,y,r=t.r]=pair,c=check(t.c*x+u.c*y);
   if(c)out[i]=term(c,r,t.p,t.e);else out.splice(i,1);
   return;
  }
  if(out.length>=64)budget();
  out.push(t);
 }
 function product(a,b){
  if(a===unit)return b;if(b===unit)return a;
  const out=[];
  for(const x of a)for(const y of b){
   tick();
   const g=gcd(x.r,y.r);
   const e=x.e&&y.e?add(x.e,y.e):x.e||y.e;
   insert(out,term(x.c*y.c*g,x.r/g*(y.r/g),x.p+y.p,e?.n.length?e:null));
  }
  return out;
 }
 function add(x,y,sign=1n){
  const n=product(x.n,y.d).slice();
  for(const t of product(y.n,x.d))insert(n,{...t,c:t.c*sign});
  return {n,d:product(x.d,y.d)};
 }
 const subtract=(x,y)=>add(x,y,-1n);
 const multiply=(x,y)=>({n:product(x.n,y.n),d:product(x.d,y.d)});
 function divide(x,y){
  if(!y.n.length)error('DivideByZero','The exact divisor is zero.');
  return multiply(x,{n:y.d,d:y.n});
 }
 // If n/d is rational, every nonzero numerator term must have a
 // corresponding denominator term with the same coefficient ratio.
 function rational(x){
  if(!x.n.length)return [0n,1n];
  const a=x.n[0];
  for(const b of x.d){
   const pair=same(a,b);if(!pair)continue;
   let n=a.c*pair[0],d=b.c*pair[1];
   if(d<0n){n=-n;d=-d}
   const g=gcd(abs(n),d);n/=g;d/=g;
   if(!subtract(x,{n:[term(n)],d:[term(d)]}).n.length)return [n,d];
  }
  return null;
 }
 function power(x,n){
  if(n<0n||n>64n)budget();
  let z=one;
  while(n){if(n&1n)z=multiply(z,x);n>>=1n;if(n)x=multiply(x,x)}
  return z;
 }
 // Integer enclosures in units of 1/S. Machin's formula uses the
 // alternating series for atan(1/q), rounded outwards term by term.
 function pi(S){
  function atan(q){
   let lo=0n,hi=0n,p=q;
   for(let k=1n;;k+=2n,p*=q*q){
    tick();const m=S/(k*p);
    if(k%4n===1n){lo+=m;hi+=m+1n}else{lo-=m+1n;hi-=m}
    if(!m)return [lo,hi];
   }
  }
  const [a,b]=atan(5n),[c,d]=atan(239n);
  return [16n*a-4n*d,16n*b-4n*c];
 }
 function sign(sum){
  if(!sum.length)return 0;
  if(sum.every(t=>t.c>0n))return 1;
  if(sum.every(t=>t.c<0n))return -1;
  if(sum.some(t=>t.e))unsupported('Ordering this sum of exponentials needs a separation proof.');
  for(let bits=16n;bits<=2048n;bits*=2n){
   const S=1n<<bits;
   const [L,H]=sum.some(t=>t.p)?pi(S):[0n,0n];
   let lo=0n,hi=0n;
   for(const t of sum){
    tick(t.p+1);
    let a=isqrt(t.r*S*S),b=a+1n;
    for(let j=0;j<t.p;j++){a=a*L/S;b=(b*H+S-1n)/S}
    lo+=t.c*(t.c>0n?a:b);hi+=t.c*(t.c>0n?b:a);
   }
   if(lo>0n)return 1;if(hi<0n)return -1;
  }
  budget();
 }
 function read(r,constants,definition=false,localPi=false){
  line=r.line;
  let family='';
  function use(tag){
   if(family&&family!==tag)unsupported('A mixed pi and exponential identity needs a separate proof.');
   family=tag;
  }
  function expr(min=0,depth=0){
   tick();if(depth>40)budget();
   const tok=r.v;
   let a;
   if(r.take('-'))a=subtract(integer(0n),expr(3,depth+1));
   else if(r.take('(')){a=expr(0,depth+1);r.need(')')}
   else if(/^\d+(\.\d+)?$/.test(tok)){
    if(tok.length>1024)budget();
    const [whole,frac='']=tok.split('.');r.pos++;
    a=divide(integer(BigInt(whole+frac)),integer(10n**BigInt(frac.length)));
   }else if(constants.has(tok)){
    const c=constants.get(tok);r.pos++;
    if(c.num)unsupported('Use an exact constant without a wrapping or clamping policy.');
    if(c.family)use(c.family);
    a=c.value||integer(check(BigInt(c.text)));
   }else if(r.take('pi')){
    if(localPi)unsupported('A runtime name shadows pi. Rename it to use the exact constant.');
    use('pi');a={n:[term(1n,1n,1)],d:unit};
   }else if(tok==='sqrt'||tok==='exp'||tok==='log'){
    r.pos++;r.need('(');
    const x=expr(0,depth+1);r.need(')');
    if(tok==='sqrt'){
     const q=rational(x);
     if(!q)unsupported('sqrt in exact arithmetic needs a rational radicand.');
     const [n,d]=q;if(n<0n)error('NegativeRoot','The exact square root has a negative radicand.');
     const terms=[];if(n)insert(terms,term(1n,check(n*d)));
     a=n?{n:terms,d:[term(d)]}:integer(0n);
    }else if(tok==='exp'){
     if([...x.n,...x.d].some(t=>t.e||t.p))unsupported('An exponent must be algebraic.');
     use('exp');a=x.n.length?{n:[term(1n,1n,0,x)],d:unit}:one;
    }else{
     const t=x.n[0];
     if(x.n.length!==1||x.d.length!==1||t.c!==x.d[0].c||t.r!==x.d[0].r||t.p||x.d[0].p||x.d[0].e)
      unsupported('Only log of an exact exponential or 1 is supported.');
     a=t.e||integer(0n);
    }
   }else unsupported('Expected a closed exact expression. Use literals and earlier constants.');
   while(Object.hasOwn(ops,r.v)&&ops[r.v]>=min){
    const op=r.v;r.pos++;
    const b=expr(ops[op]+(op==='**'?0:1),depth+1);
    if(op==='**'){
     const n=rational(b);if(!n||n[1]!==1n)unsupported('Use an integer exponent in 0..64.');
     a=power(a,n[0]);
    }else a=op==='+'?add(a,b):op==='-'?subtract(a,b):op==='*'?multiply(a,b):divide(a,b);
   }
   return a;
  }
  const a=expr();
  if(definition)return {value:a,family};
  if(comparisons.includes(r.v)){
   const op=r.v;r.pos++;const diff=subtract(a,expr());
   if(op==='=='||op==='!=')return {k:'truth',v:(diff.n.length===0)===(op==='=='),line};
   const s=sign(diff.n)*sign(diff.d);
   return {k:'truth',v:op==='<'?s<0:op==='>'?s>0:op==='<='?s<=0:s>=0,line};
  }
  const q=rational(a);
  if(!q||q[1]!==1n)unsupported('Exact expressions entering integer code must yield an integer or comparison. Keep fractional intermediates inside exact(...).');
  return {k:'num',v:q[0],line};
 }
 return {read};
}
return {context};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=RaptorExact;
