/* A specialization of a checked, straight-line integer function. No inference
   here changes admission. numbers.js has already expanded wrapping and clamping
   at the precise operations where they take effect. Compute on that expanded
   tree over Z. A caller must check each input's lo, hi and nonzero before
   converting it to the storage type. No other preconditions are accepted. */
'use strict';
const skip=Symbol('use the general path');
const need=b=>{if(!b)throw skip};
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
const span=values=>[values.reduce(min),values.reduce(max)];
const widths=[8,16,32,64,128];
function width(lo,hi,least=8){
 need(lo<=hi);
 const signed=lo<0n;
 for(const bits of widths){
  const top=1n<<BigInt(bits-Number(signed));
  if(bits>=least&&(!signed||lo>=-top)&&hi<top)return {type:(signed?'i':'u')+bits,bits,signed};
 }
 throw skip;
}
const describe=(lo,hi)=>({...width(lo,hi),lo:String(lo),hi:String(hi)});
function ctype(type){
 if(!/^[ui](8|16|32|64|128)$/.test(type))throw Error('Unknown integer width');
 if(type==='i128'||type==='u128')return type==='i128'?'__int128_t':'__uint128_t';
 return (type[0]==='u'?'u':'')+'int'+type.slice(1)+'_t';
}
// Use two words for constants beyond C++'s integer literal range. Form a signed
// minimum by subtracting one from a representable negative value.
function literal(value){
 const n=BigInt(value);
 if(n<-(1n<<127n)||n>=1n<<128n)throw RangeError('Integer outside the native range');
 if(n===-(1n<<63n))return 'INT64_MIN';
 if(n<-(1n<<63n))return '(-__int128_t('+literal(-n-1n)+') - 1)';
 if(n<0n)return '(-INT64_C('+(-n)+'))';
 if(n<1n<<63n)return 'INT64_C('+n+')';
 if(n<1n<<64n)return 'UINT64_C('+n+')';
 return '((__uint128_t('+literal(n>>64n)+') << 64) | '+literal(BigInt.asUintN(64,n))+')';
}

// Return both the result interval and any hidden arithmetic which must fit.
// In particular, C++ remainder is undefined if the quotient overflows.
function bounds(op,a,b){
 const {lo:l,hi:h}=a,{lo:m,hi:n}=b;
 if(op==='+')return [l+m,h+n];
 if(op==='-')return a===b?[0n,0n]:[l-n,h-m];
 if(op==='*'){
  if(a===b)return [l<=0n&&h>=0n?0n:min(l*l,h*h),max(l*l,h*h)];
  return span([l*m,l*n,h*m,h*n]);
 }
 if(op==='min')return [min(l,m),min(h,n)];
 if(op==='max')return [max(l,m),max(h,n)];
 need(op==='/'||op==='%');
 // On each side of zero the extrema of a truncating quotient are at
 // rectangle corners. A split interval is allowed only by an input guard.
 const divisors=[m,n];
 if(m<=0n&&n>=0n){
  need(b.nonzero);
  if(m<0n)divisors.push(-1n);
  if(n>0n)divisors.push(1n);
 }
 const q=span(divisors.filter(x=>x!==0n).flatMap(x=>[l/x,h/x]));
 if(op==='/')return q;
 const r=max(-m,n)-1n;
 return [max(min(0n,l),-r),min(max(0n,h),r),...q];
}

// Match the evaluated dataflow, including aliases, never parameter spelling.
// A wrapped sum *inside* a division is not an ordinary average.
function pattern(inputs,result){
 if(inputs.length!==2)return 'other';
 const sum=x=>x?.op==='+'&&((x.a.input===0&&x.b.input===1)||(x.a.input===1&&x.b.input===0));
 if(sum(result))return 'add';
 if(result.op==='/'&&sum(result.a)&&result.b.constant===2n)return 'average';
 if(inputs[0].signed||inputs[0].type!==inputs[1].type)return 'other';
 const modulus=1n<<BigInt(inputs[0].bits);
 if(result.op==='%'&&sum(result.a)&&result.b.constant===modulus)return 'wrap_add';
 if(result.op==='min'&&(sum(result.a)&&result.b.constant===modulus-1n||
                      sum(result.b)&&result.a.constant===modulus-1n))return 'clamp_add';
 return 'other';
}

function eligible(fn){
 need(fn?.mode==='finite'&&fn.type==='int'&&!fn.unit&&!fn.maybe&&!fn.service&&!fn.deep&&
      !fn.externalIO&&!fn.fields&&!fn.gives&&!fn.resources&&!fn.probe&&!fn.risky&&
      !fn.failures.length&&!fn.requires.length&&!fn.pacts?.length&&
      fn.body.length<=128&&fn.body.at(-1)?.k==='return');
}

// A helper has no machine ABI here. Prove its declarations using actual
// argument intervals and exact intermediate values, never a callee summary.
// Keep the recorded checks as an independent veto, even at a memo hit.
const excludesZero=v=>v.nonzero||v.lo>0n||v.hi<0n;
function admits(p,v,checks){
 need(!p.check&&!p.flow&&!p.changed&&!p.out&&
      (p.domain==null||v.lo>=p.domain[0]&&v.hi<=p.domain[1])&&
      (p.floor==null||v.lo>=p.floor)&&(p.ceiling==null||v.hi<=p.ceiling)&&
      (!p.nonzero||excludesZero(v)));
 need(checks==null||Array.isArray(checks)&&checks.every(c=>!c.check&&
   (c.k==='over'?v.hi<=c.limit:c.k==='under'?v.lo>=c.limit:c.k==='zero'&&excludesZero(v))));
}
// Only simple comparisons folded into scalar entry guards are supported.
// In particular, a relational requirement cannot be inferred from a callee's
// result or silently assumed true at an internal call.
function demand(e,env){
 need(e&&!e.check);
 if(e.k==='logic'&&e.op==='and'){demand(e.a,env);demand(e.b,env);return}
 need(e.k==='binary'&&!e.a.check&&!e.b.check);
 const left=e.a.k==='name',x=left?e.a:e.b,c=left?e.b:e.a;
 need(x.k==='name'&&env.has(x.name)&&c.k==='num'&&typeof c.v==='bigint');
 const v=env.get(x.name),a=left?v:{lo:c.v,hi:c.v},b=left?{lo:c.v,hi:c.v}:v;
 switch(e.op){
  case '<': return need(a.hi<b.lo);
  case '<=':return need(a.hi<=b.lo);
  case '>': return need(a.lo>b.hi);
  case '>=':return need(a.lo>=b.hi);
  case '==':return need(v.lo===c.v&&v.hi===c.v);
  case '!=':return need(v.hi<c.v||v.lo>c.v||c.v===0n&&excludesZero(v));
  default:throw skip;
 }
}
// Apply identities only after evaluating both operands in the checked graph.
// An explicit clamp or wrap is a distinct operation in that graph. A call's
// declarations and argument obligations are still visited even if its value
// later becomes dead. No identity here requires reassociating machine words.
const constant=n=>({constant:n,lo:n,hi:n,ref:{constant:String(n)}});
const same=(x,y)=>x===y||(x.constant!==undefined&&x.constant===y.constant);
function simplify(op,a,b){
 const zero=()=>constant(0n);
 if(op==='-'){
  if(same(a,b))return zero();
  if(b.constant===0n)return a;
  if(a.op==='+'){
   if(same(a.a,b))return a.b;
   if(same(a.b,b))return a.a;
  }
  if(b.op==='-'&&same(a,b.a))return b.b;
 }
 if(op==='+'){
  if(a.constant===0n)return b;
  if(b.constant===0n)return a;
  if(a.op==='-'&&same(a.b,b))return a.a;
  if(b.op==='-'&&same(b.b,a))return b.a;
  // Truncating division satisfies (x / y) * y + (x % y) = x for
  // either sign. Both operations have already proved y != 0.
  const recover=(m,r)=>{
   if(m.op!=='*'||r.op!=='%')return;
   const pair=(q,d)=>q.op==='/'&&same(q.a,r.a)&&same(q.b,r.b)&&same(d,r.b);
   if(pair(m.a,m.b)||pair(m.b,m.a))return r.a;
  };
  return recover(a,b)||recover(b,a);
 }
 if(op==='*'){
  if(a.constant===0n||b.constant===0n)return zero();
  if(a.constant===1n)return b;
  if(b.constant===1n)return a;
 }
 if(op==='/'||op==='%'){
  need(excludesZero(b));
  if(b.constant===1n)return op==='/'?a:zero();
  if(same(a,b))return op==='/'?constant(1n):zero();
  if(a.op==='*'){
   const other=same(a.a,b)?a.b:same(a.b,b)?a.a:null;
   if(other)return op==='/'?other:zero();
  }
 }
 if((op==='min'||op==='max')&&same(a,b))return a;
}
// Preserve original ordered-operation evidence and numbering in the plan.
// Scalar emission follows only edges reachable from its canonical result.
function liveIndices(nodes,root){
 const live=new Set();
 function mark(r){
  if(r.index===undefined||live.has(r.index))return;
  live.add(r.index);
  const node=nodes[r.index];
  mark(node.a);mark(node.b);
 }
 mark(root);
 return [...live].sort((a,b)=>a-b);
}
function infer(fn,helpers=null){
 eligible(fn);need(fn.params.length);
 const env=new Map(),intermediates=[],modes=new Set();
 const inputs=fn.params.map((p,input)=>{
  need(p.type==='int'&&!p.changed&&!p.out&&!env.has(p.name));
  // Only bounds checked on entry. In particular do not borrow an inferred
  // range from call sites, which need not constrain an external invocation.
  const lows=[p.domain?.[0],p.floor].filter(x=>x!=null);
  const highs=[p.domain?.[1],p.ceiling].filter(x=>x!=null);
  need(lows.length&&highs.length);
  const lo=lows.reduce(max),hi=highs.reduce(min),nonzero=!!p.nonzero;
  const info=describe(lo,hi);
  need(info.bits<=64&&!(lo===0n&&hi===0n&&nonzero));
  env.set(p.name,{input,lo,hi,nonzero,ref:{input}});
  return {name:p.name,...info,nonzero,semantics:p.num?.how||(p.domain?'fit':'integer')};
 });
 let visits=0;
 const active=new Set(),calls=new Map(),ops=new Map();
 function invoke(e,outer){
  const f=helpers.get(e.name);
  eligible(f);
  need(!active.has(f)&&e.args.length===f.params.length&&
       (!e.fits||e.fits.length===f.params.length));
  const local=new Map(),refs=[];
  for(const [i,p] of f.params.entries()){
   need(p.type==='int'&&!local.has(p.name));
   const v=expr(e.args[i],outer);
   admits(p,v,e.fits?.[i]);local.set(p.name,v);refs.push(v.ref);
  }
  if(e.need){
   need(!e.need.check&&e.need.k==='need'&&e.need.params?.length===f.params.length&&
        e.need.params.every((n,i)=>n===f.params[i].name)&&Array.isArray(e.need.demands));
   for(const d of e.need.demands)demand(d,local);
  }
  const key=JSON.stringify([f.name,refs]);
  if(calls.has(key))return calls.get(key);
  const result=body(f,local);
  calls.set(key,result);
  return result;
 }
 function expr(e,env){
  need(++visits<=256&&e&&!e.check&&(!helpers||!e.flow));
  if(e.within&&!e.within.calm)modes.add(e.within.how);
  if(e.k==='name'){need(env.has(e.name));return env.get(e.name)}
  if(e.k==='num'){
   const n=e.v;need(typeof n==='bigint');width(n,n);
   return constant(n);
  }
  const call=e.k==='call'&&['min','max'].includes(e.name)&&e.args.length===2;
  if(helpers&&e.k==='call'&&!call)return invoke(e,env);
  need(call||e.k==='binary'&&['+','-','*','/','%'].includes(e.op));
  const op=call?e.name:e.op,a=expr(call?e.args[0]:e.a,env),b=expr(call?e.args[1]:e.b,env);
  // Only arithmetic operators commute. Function arguments stay ordered.
  const key=helpers&&JSON.stringify([op,a.ref,b.ref]);
  if(helpers&&ops.has(key))return ops.get(key);
  if(helpers){
   const simple=simplify(op,a,b);
   if(simple)return simple;
  }
  const range=bounds(op,a,b),[lo,hi]=range;
  // Both operands, the result and any implicit quotient must be representable
  // in one type *before* evaluation. C++ promotes small integers to int, so
  // explicitly choose at least 32 bits, including unsigned 16 x 16 products.
  const all=span([a.lo,a.hi,b.lo,b.hi,...range]);
  const compute=width(...all),scalar=width(...all,32),index=intermediates.length;
  intermediates.push({op,a:a.ref,b:b.ref,...describe(lo,hi),compute,scalar});
  const reversed=helpers&&['+','*','min','max'].includes(op)&&
      ops.get(JSON.stringify([op,b.ref,a.ref]));
  const v=reversed||{op,a,b,lo,hi,ref:{index}};
  if(helpers)ops.set(key,v);
  return v;
 }
 // Each activation has its own bindings. All operations receive fresh global
 // indices, so reassignment cannot change a caller's or a prior call's value.
 function body(f,env){
  const vars=new Map();
  if(helpers){
   need(!f.assertions?.length&&!f.when&&!f.hazards?.size);
   for(const d of f.demands||[])demand(d,env);
   active.add(f);
  }
  for(const s of f.body.slice(0,-1)){
   need(!s.path&&!s.check&&(!s.type||s.type==='int'));
   need(s.k==='set'?env.has(s.name):['let','var'].includes(s.k)&&!env.has(s.name));
   const v=expr(s.e,env);
   if(helpers){
    need(!s.act&&!s.flow);
    if(s.k==='var')vars.set(s.name,s);
    const decl=s.k==='set'?vars.get(s.name):s;
    need(decl);admits(decl,v,s.fit);
   }
   env.set(s.name,v);
  }
  const ret=f.body.at(-1);need(!ret.check);
  const v=expr(ret.e,env);
  if(helpers){admits(f,v,ret.fit);active.delete(f)}
  return v;
 }
 const result=body(fn,env),output=describe(result.lo,result.hi);
 if(helpers)need(calls.size);
 need(output.bits<=64);
 // Peak width, with the first operation of that width as representative.
 // The per-operation types above govern all casts, including signedness.
 const peak=(key,initial)=>intermediates.reduce((w,x)=>x[key].bits>w.bits?x[key]:w,intermediates[0]?.[key]||initial);
 const compute=peak('compute',width(result.lo,result.hi));
 const scalar=peak('scalar',width(result.lo,result.hi,32));
 const bits=compute.bits;
 return {name:fn.name,semantics:modes.size>1?'mixed':[...modes][0]||'integer',
         inputs,output,compute,scalar,intermediates,result:result.ref,
         ...(helpers?{live:liveIndices(intermediates,result.ref)}:{}),
         vector:{bits,lanes:256/bits},pattern:pattern(inputs,result)};
}
function callPlan(functions){
 if(functions.length<2)return null;
 const helpers=new Map(functions.map(f=>[f.name,f]));
 if(helpers.size!==functions.length)return null;
 try{return infer(functions.at(-1),helpers)}catch(e){if(e===skip)return null;throw e}
}
function plan(fn){
 try{return infer(fn)}catch(e){if(e===skip)return null;throw e}
}

// Generate a single expression. An immediately invoked lambda gives each
// intermediate one evaluation and prevents source names from shadowing C++
// identifiers. The surrounding wrapper supplies already validated arguments.
function scalar(p,args){
 if(args.length!==p.inputs.length)throw Error('Wrong number of scalar inputs');
 const params=p.inputs.map((x,i)=>'[[maybe_unused]] '+ctype(x.type)+' wi'+i);
 const ref=x=>x.input!==undefined?'wi'+x.input:x.index!==undefined?'wv'+x.index:literal(x.constant);
 const lines=(p.live||p.intermediates.map((_,i)=>i)).map(i=>{
  const s=p.intermediates[i];
  const cast=x=>ctype(s.scalar.type)+'('+ref(x)+')',a=cast(s.a),b=cast(s.b);
  const value=s.op==='min'||s.op==='max'?a+(s.op==='min'?' < ':' > ')+b+' ? '+a+' : '+b:a+' '+s.op+' '+b;
  return '[[maybe_unused]] const '+ctype(s.type)+' wv'+i+' = '+ctype(s.type)+'('+value+');';
 });
 lines.push('return '+ctype(p.output.type)+'('+ref(p.result)+');');
 return '([]('+params.join(', ')+'){ '+lines.join(' ')+' }('+args.map(x=>'('+x+')').join(', ')+'))';
}
module.exports={plan,callPlan,scalar,ctype,literal};
