/* The finite_int island. Finite binary64, round to nearest with ties to even.
   Store the exact dyadic (-1)^neg * m * 2^e. No host floating operation
   evaluates user arithmetic. There is one rounding per binary operator. */
const Finite=(()=>{
'use strict';
const MAX_TEXT=4096;
const unit=1n<<52n, carry=unit<<1n;
const MAX_INT=carry-1n, MAX_INPUT=1n<<1024n;
const messages=Object.freeze({
 EncodingError:'Supply valid UTF-8.',
 NumberFormatError:'Expected a signed decimal with an optional decimal point and exponent.',
 NaNError:'NaN cannot enter a finite expression.',
 InfinityError:'Infinity cannot enter a finite expression.',
 SizeLimitError:'A finite decimal operand exceeds the 4096-byte input limit.',
 FloatUnderflowError:'The rounded nonzero calculation would be subnormal or vanish.',
 FloatOverflowError:'The rounded value exceeds the binary64 exponent range.',
 DivideByZeroError:'The floating divisor is positive or negative zero.',
 NegativeRootError:'A real square root requires a nonnegative value.',
 InexactIntegerError:'real(int) needs an exact conversion. finite_int needs an integral result in the safe conversion range.'
});
const errors=Object.freeze(Object.keys(messages));
const bad=(code,line)=>({ok:false,code,line,message:messages[code]||'Unsupported finite expression.'});
const ok=value=>({ok:true,value});
const value=(neg,m,e)=>({ok:true,neg,m,e});
const zero=neg=>value(neg,0n,0);
const shift=(m,n)=>m<<BigInt(n);
const length=m=>m.toString(2).length;
function finish(neg,m,e,line){
 if(m===carry){m=unit;e++}
 if(m<unit||e< -1074)return bad('FloatUnderflowError',line);
 if(e>971)return bad('FloatOverflowError',line);
 return value(neg,m,e);
}
// Round n/d * 2^p. Find the binade before rounding, then compare
// twice the remainder to the denominator. The minimum exponent is
// clamped to the actual subnormal spacing so rounding into the
// smallest normal value is accepted even at the half-ulp boundary.
function round(neg,n,d,p,line){
 if(n===0n)return zero(neg);
 let k=length(n)-length(d);
 if(k>=0?n<shift(d,k):shift(n,-k)<d)k--;
 const top=k+p;
 if(top>1023)return bad('FloatOverflowError',line);
 if(top< -1023)return bad('FloatUnderflowError',line);
 const e=Math.max(-1074,top-52);
 if(p>=e)n=shift(n,p-e);else d=shift(d,e-p);
 let m=n/d;
 const twice=(n%d)<<1n;
 if(twice>d||(twice===d&&(m&1n)))m++;
 return finish(neg,m,e,line);
}
function fromInt(x,line){
 if(x>=MAX_INPUT||x<=-MAX_INPUT)return bad('FloatOverflowError',line);
 const n=x<0n?-x:x;
 const r=round(x<0n,n,1n,0,line);
 if(r.ok&&r.e>0&&shift(r.m,r.e)!==n)return bad('InexactIntegerError',line);
 return r;
}
const decimal=/^([+-]?)(?:([0-9]+)(?:\.([0-9]*))?|\.([0-9]+))(?:[Ee]([+-]?[0-9]+))?$/;
function fromText(bytes,line){
 if(!(bytes instanceof Uint8Array))return bad('TypeMismatchError',line);
 if(bytes.length>MAX_TEXT)return bad('SizeLimitError',line);
 let s;
 try{s=new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(bytes)}
 catch{return bad('EncodingError',line)}
 if(/^[+-]?nan$/i.test(s))return bad('NaNError',line);
 if(/^[+-]?(?:inf|infinity)$/i.test(s))return bad('InfinityError',line);
 const parts=decimal.exec(s);
 if(!parts)return bad('NumberFormatError',line);
 const neg=parts[1]==='-',frac=parts[3]||parts[4]||'';
 const digits=((parts[2]||'')+frac).replace(/^0+/,'');
 if(digits==='')return zero(neg);
 // Saturate huge exponents before constructing any powers of ten.
 // The mantissa has at most 4096 digits, so 8192 is beyond recovery.
 const exponent=parts[5]||'0';
 let size=0;
 for(const c of exponent)if(c!=='-'&&c!=='+')size=Math.min(8192,size*10+c.charCodeAt(0)-48);
 const scale=(exponent[0]==='-'?-size:size)-frac.length;
 const first=digits.length-1+scale;
 if(first>308)return bad('FloatOverflowError',line);
 if(first< -308)return bad('FloatUnderflowError',line);
 const magnitude=BigInt(digits);
 return scale>=0?round(neg,magnitude*10n**BigInt(scale),1n,0,line)
                :round(neg,magnitude,10n**BigInt(-scale),0,line);
}
function root(x,line){
 if(!x.m)return x;
 if(x.neg)return bad('NegativeRootError',line);
 const e=Math.floor((x.e+52)/2)-52;
 const n=shift(x.m,x.e-2*e);
 // n has 105 or 106 bits. Newton steps descend from the strict upper
 // bound 2^53. Test the midpoint in integers, without a second rounding.
 let m=carry;
 for(;;){
  const next=(m+n/m)>>1n;
  if(next>=m)break;
  m=next;
 }
 const midpoint=2n*m+1n;
 if(4n*n>midpoint*midpoint)m++;
 return finish(false,m,e,line);
}
const arithmetic=new Set(['+','-','*','/']);
const comparisons=new Set(['==','!=','<','>','<=','>=']);
function apply(op,x,y,line){
 if(op==='*')return round(x.neg!==y.neg,x.m*y.m,1n,x.e+y.e,line);
 if(op==='/'){
  if(y.m===0n)return bad('DivideByZeroError',line);
  return round(x.neg!==y.neg,x.m,y.m,x.e-y.e,line);
 }
 const e=Math.min(x.e,y.e);
 const signed=(a,neg)=>shift(neg?-a.m:a.m,a.e-e);
 const negativeY=op==='-'?!y.neg:y.neg;
 const a=signed(x,x.neg),b=signed(y,negativeY);
 if(op==='+'||op==='-'){
  const t=a+b;
  if(!t)return zero(x.neg&&negativeY);
  return round(t<0n,t<0n?-t:t,1n,e,line);
 }
 const truth=op==='=='?a===b:op==='!='?a!==b:op==='<'?a<b:op==='>'?a>b:op==='<='?a<=b:a>=b;
 return fromInt(truth?1n:0n,line);
}
function asInt(x,line){
 if(!x.ok)return x;
 if(!x.m)return ok(0n);
 const i=shift(x.m,x.e);
 if(i>MAX_INT||shift(i,-x.e)!==x.m)return bad('InexactIntegerError',line);
 return ok(x.neg?-i:i);
}
function evaluate(expr,getValue,line){
 if(expr.k==='num')return fromInt(expr.v,line);
 if(expr.k==='call'&&expr.name==='real'){
  const arg=expr.args[0],v=arg.k==='num'?arg.v:getValue(arg.name);
  return typeof v==='bigint'?fromInt(v,line):fromText(v,line);
 }
 if(expr.k==='call'&&expr.name==='sqrt'){
  const x=evaluate(expr.args[0],getValue,line);
  return x.ok?root(x,line):x;
 }
 if(expr.k==='binary'&&(arithmetic.has(expr.op)||comparisons.has(expr.op))){
  const x=evaluate(expr.a,getValue,line);
  if(!x.ok)return x;
  const y=evaluate(expr.b,getValue,line);
  return y.ok?apply(expr.op,x,y,line):y;
 }
 return bad('TypeMismatchError',line);
}
function check(expr,getType,fail){
 const tags=new Set();
 function need(...codes){for(const t of codes)tags.add(t)}
 function fold(v,line){if(!v.ok)fail(v.code,line,v.message);return v}
 function walk(e,outer=false){
  const at=e.line;
  if(e.k==='num')return fold(fromInt(e.v,at),at);
  if(e.k==='call'&&(e.name==='real'||e.name==='sqrt')){
   if(e.args.length!==1)fail('ArityError',at,'Expected one operand for '+e.name+'.');
   const arg=e.args[0];
   if(e.name==='sqrt'){
    const x=walk(arg);
    if(x)return fold(root(x,at),at);
    need('NegativeRootError');return null;
   }
   if(arg.k==='num')return walk(arg);
   if(arg.k!=='name')fail('TypeMismatchError',at,'real takes a text or integer name or an integer literal.');
   const t=getType(arg);
   if(t==='int')need('FloatOverflowError','InexactIntegerError');
   else if(t==='text'||t.startsWith('text['))
    need('EncodingError','NumberFormatError','SizeLimitError','NaNError','InfinityError','FloatOverflowError','FloatUnderflowError');
   else fail('TypeMismatchError',at,'Expected an int or text input to real.');
   return null;
  }
  if(e.k==='binary'&&(arithmetic.has(e.op)||outer&&comparisons.has(e.op))){
   const x=walk(e.a),y=walk(e.b);
   if(e.op==='/'&&y&&!y.m)fail('DivideByZeroError',at,messages.DivideByZeroError);
   if(x&&y)return fold(apply(e.op,x,y,at),at);
   if(arithmetic.has(e.op))need('FloatUnderflowError','FloatOverflowError');
   if(e.op==='/'&&!y)need('DivideByZeroError');
   return null;
  }
  fail('TypeMismatchError',at,'Use real(x), integer literals, arithmetic, sqrt, or one final comparison in finite_int.');
 }
 const constant=walk(expr,true);
 if(constant)fold(asInt(constant,expr.line),expr.line);
 else if(!comparisons.has(expr.op))need('InexactIntegerError');
 return [...tags];
}
function invoke(expr,getValue,line){
 return asInt(evaluate(expr,getValue,line),line);
}
// Independent tests inspect the computed binary encoding before conversion.
function bits(expr,getValue,line){
 const x=evaluate(expr,getValue,line);
 if(!x.ok)return x;
 const sign=x.neg?1n<<63n:0n;
 return ok(!x.m?sign:sign|(BigInt(x.e+1075)<<52n)|(x.m-unit));
}
return Object.freeze({errors,check,invoke,bits});
})();
if(typeof module!=='undefined')module.exports=Finite;
