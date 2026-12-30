'use strict';
// Extended full-domain scalar pipeline. The source arithmetic is unbounded
// integer arithmetic; datapath wires implement it in nested residue rings.
// Only the width of the final remainder (and its exact sign if negative)
// needs to survive. No sampled acceptance.
function need(ok, msg='Expected a pure fixed-range integer polynomial') {
  if(!ok) throw Error(msg);
}
function plain(x) {
  return x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&
    !x.act&&!x.path&&!x.hands&&!x.rc&&!x.counts&&!x.view;
}
function unbounded(s) {
  return plain(s)&&s.type==='int'&&(!s.declaration||s.declaration==='int')&&
    !s.nonzero&&!s.domain&&s.floor==null&&s.ceiling==null;
}
const MAX_DEGREE=8,MAX_NODES=2048,MAX_BITS=128;
const LIMIT=1n<<4096n;
const min=(a,b)=>a<b?a:b, max=(a,b)=>a>b?a:b;
const bitlength=n=>n===0n?0:n.toString(2).length;
function bounded(n){
  need(typeof n==='bigint'&&n> -LIMIT&&n<LIMIT,'Polynomial coefficient or interval exceeds 4096 bits');
  return n;
}
function exactWidth(lo,hi) {
  // For negative x, (-x-1) gives the number of non-sign bits.
  return lo>=0n ? Math.max(1,bitlength(hi)) :
    Math.max(1,1+Math.max(bitlength(-lo-1n),bitlength(max(hi,0n))));
}
function choose(n,k){
  let x=1n;
  for(let i=1;i<=k;i++)x=x*BigInt(n-i+1)/BigInt(i);
  return x;
}
// Telescoping (j+1)^(d+1)-j^(d+1) gives d+1 times S_d plus lower sums.
function moments(start,n,degree) {
  const sums=[n];
  for(let d=1;d<=degree;d++){
    let rem=n**BigInt(d+1);
    for(let k=0;k<d;k++) rem-=choose(d+1,k)*sums[k];
    const div=BigInt(d+1);
    need(rem%div===0n,'Power sum division must be exact');
    sums.push(bounded(rem/div));
  }
  return sums.map((_,d)=>bounded(sums.slice(0,d+1)
    .reduce((sum,s,k)=>sum+choose(d,k)*start**BigInt(d-k)*s,0n)));
}
// f(x)=a*x+b; compute f^n(x)=A*x+B*b without unrolling n.
function affinePower(a,n) {
  let A=1n,B=0n,p=a,q=1n;
  while(n>0n) {
    if(n&1n){ B=bounded(p*B+q); A=bounded(p*A); }
    n>>=1n;
    if(n) {q=bounded(p*q+q);p=bounded(p*p);}
  }
  return [A,B];
}
// Signed digit synthesis minimizes consecutive runs of set bits. The
// certificate is checked against the original constant modulo the wire
// width before the candidate is considered.
function signedDigits(k,bits){
  let n=BigInt.asIntN(bits,k),sign=n<0n?-1:1;
  if(n<0n)n=-n;
  const out=[];
  for(let shift=0;n>0n;shift++){
    let digit=0n;
    if(n&1n)digit=(n&3n)===1n?1n:-1n;
    if(digit&&shift<bits)out.push({shift,sign:sign*Number(digit)});
    n=(n-digit)>>1n;
  }
  const check=out.reduce((s,d)=>s+BigInt(d.sign)*(1n<<BigInt(d.shift)),0n);
  need(BigInt.asUintN(bits,k)===BigInt.asUintN(bits,check),'Constant plan certificate mismatch');
  return out;
}
function lower(f) {
  need(unbounded(f)&&f.mode==='finite'&&!f.unit&&!f.maybe&&!f.service&&!f.deep&&
    !f.externalIO&&!f.fields&&!f.gives&&!f.resources&&!f.probe&&!f.risky&&
    !f.failures.length&&!f.requires.length&&!f.assertions.length&&!f.when&&
    !f.pacts?.length&&f.params.length,'Expected one total scalar function');
  const env=new Map(),mutable=new Set(),ranges=[];
  const inputs=f.params.map((p,i)=>{
    need(plain(p)&&p.type==='int'&&!p.changed&&!p.out&&!p.nonzero&&
      p.floor==null&&p.ceiling==null&&!env.has(p.name)&&/^[ui](8|16|32|64|128)$/.test(p.declaration),
      'Each input must be a full-domain integer');
    const bits=Number(p.declaration.slice(1)),signed=p.declaration.startsWith('i'),port='x'+i;
    const lo=signed?-(1n<<BigInt(bits-1)):0n,hi=(1n<<BigInt(bits-Number(signed)))-1n;
    need(p.domain?.[0]===lo&&p.domain[1]===hi);
    env.set(p.name,[{port,lo,hi,bits,signed,id:i}]);
    return {name:p.name,port,bits,signed};
  });
  let nodes=0,id=inputs.length;
  const known=new Map(),literals=new Map();
  function literal(n){
    bounded(n);
    if(!literals.has(n))literals.set(n,{constant:n,lo:n,hi:n,id:id++});
    return literals.get(n);
  }
  const zero=literal(0n),one=literal(1n);
  function op(k,a,b){
    if(k==='+'||k==='*'){
      if(a.id>b.id)[a,b]=[b,a];
      if(k==='+'){
        if(a.constant===0n)return b;
        if(b.constant===0n)return a;
      }else{
        if(a.constant===0n||b.constant===0n)return zero;
        if(a.constant===1n)return b;
        if(b.constant===1n)return a;
      }
    }else if(k==='-'){
      if(b.constant===0n)return a;
      if(a===b)return zero;
    }else need(false);
    if(a.constant!=null&&b.constant!=null)
      return literal(k==='+'?a.constant+b.constant:k==='-'?a.constant-b.constant:a.constant*b.constant);
    // Normalize literal factors locally before CSE. This collapses expanded
    // degree-eight coefficients like 7*(a*10) + 3*a back to 73*a.
    const scale=n=>n.op==='*'&&n.a.constant!=null?[n.a.constant,n.b]:
      n.op==='*'&&n.b.constant!=null?[n.b.constant,n.a]:[1n,n];
    if(k==='*'){
      const c=a.constant??b.constant,other=a.constant!=null?b:a;
      if(c!=null){
        const [d,base]=scale(other);
        if(base!==other)return op('*',literal(bounded(c*d)),base);
      }
    }else{
      const [c,x]=scale(a),[d,y]=scale(b);
      if(x===y)return op('*',literal(bounded(c+(k==='+'?d:-d))),x);
    }
    const key=k+':'+a.id+':'+b.id;
    if(known.has(key))return known.get(key);
    let lo,hi;
    if(k==='+'){lo=a.lo+b.lo;hi=a.hi+b.hi;}
    else if(k==='-'){lo=a.lo-b.hi;hi=a.hi-b.lo;}
    else {
      const corners=[a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi];
      lo=a===b?(a.lo<=0n&&a.hi>=0n?0n:min(a.lo*a.lo,a.hi*a.hi)):corners.reduce(min);
      hi=a===b?max(a.lo*a.lo,a.hi*a.hi):corners.reduce(max);
    }
    bounded(lo);bounded(hi);
    need(++nodes<=MAX_NODES,'Polynomial datapath exceeds the operation limit');
    const node={op:k,a,b,lo,hi,id:id++};
    known.set(key,node);
    return node;
  }
  function trim(p) {
    while(p.length>1&&p.at(-1)===zero)p.pop();
    need(p.length<=MAX_DEGREE+1,'Loop index degree exceeds eight');
    return p;
  }
  function add(k,a,b){
    return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>op(k,a[i]||zero,b[i]||zero)));
  }
  function mul(a,b){
    if(a.length===1&&a[0]===zero||b.length===1&&b[0]===zero)return [zero];
    need(a.length+b.length-2<=MAX_DEGREE,'Loop index degree exceeds eight');
    const out=Array(a.length+b.length-1).fill(zero);
    for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)
      out[i+j]=op('+',out[i+j],op('*',a[i],b[j]));
    return trim(out);
  }
  function read(e,scope){
    need(plain(e));
    if(e.k==='num')return [literal(e.v)];
    if(e.k==='name'){
      need(scope.has(e.name),'Loop contributions must be independent of other updated accumulators');
      return scope.get(e.name);
    }
    need(e.k==='binary'&&['+','-','*'].includes(e.op));
    const a=read(e.a,scope),b=read(e.b,scope);
    return e.op==='*'?mul(a,b):add(e.op,a,b);
  }
  function bind(s,scope){
    need(unbounded(s)&&(s.k==='let'||s.k==='var')&&!scope.has(s.name));
    scope.set(s.name,read(s.e,scope));
  }
  const iszero=p=>p.length===1&&p[0]===zero;
  // Represent a loop update as (a(i),b(i)) in a(i)*acc + b(i).
  // Explicitly refuse every nonlinear use of the accumulator.
  function linear(e,scope,target){
    need(plain(e));
    if(e.k==='name'&&e.name===target)return [[one],[zero]];
    if(e.k!=='binary')return [[zero],read(e,scope)];
    need(['+','-','*'].includes(e.op));
    const [a,b]=linear(e.a,scope,target),[c,d]=linear(e.b,scope,target);
    if(e.op!=='*')return [add(e.op,a,c),add(e.op,b,d)];
    need(iszero(a)||iszero(c),'Expected affine accumulator update');
    return [add('+',mul(a,d),mul(b,c)),mul(b,d)];
  }
  function fold(loop){
    need(plain(loop)&&!loop.from&&!env.has(loop.name)&&Number.isSafeInteger(loop.count)&&loop.count>=0);
    const start=bounded(loop.start),n=BigInt(loop.count),scope=new Map(env),updates=new Map();
    for(const s of loop.body)if(s.k==='set'){
      need(mutable.has(s.name)&&scope.delete(s.name),'Expected one update per independent accumulator');
    }
    scope.set(loop.name,[zero,one]);
    let powers=[n],affine=[];
    for(const s of loop.body){
      if(s.k!=='set'){need(!env.has(s.name));bind(s,scope);continue;}
      need(plain(s));
      const [a,b]=linear(s.e,scope,s.name);
      need(a.length===1&&a[0].constant!=null,'Expected loop-invariant literal affine factor');
      const factor=a[0].constant,base=env.get(s.name)[0];
      let value;
      if(factor===1n) {
        if(b.length>powers.length)powers=moments(start,n,b.length-1);
        const total=b.reduce((sum,c,i)=>op('+',sum,op('*',c,literal(powers[i]))),zero);
        value=op('+',base,total);
      }else{
        need(b.length===1,'Nonunit affine recurrence requires a loop-invariant offset');
        const [A,B]=affinePower(factor,n);
        value=op('+',op('*',literal(A),base),op('*',literal(B),b[0]));
        affine.push({target:s.name,factor:String(factor),scale:String(A),offsetScale:String(B)});
      }
      updates.set(s.name,[value]);
    }
    need(updates.size);
    for(const [name,result] of updates)env.set(name,result);
    ranges.push({start:String(start),count:loop.count,moments:powers.map(String),affine});
  }
  for(const s of f.body.slice(0,-1)){
    if(s.k==='for')fold(s);
    else{
      bind(s,env);
      if(s.k==='var')mutable.add(s.name);
    }
  }
  const ret=f.body.at(-1);
  need(plain(ret)&&ret.k==='return'&&plain(ret.e));
  let e=ret.e,modulus;
  if(e.k==='binary'&&e.op==='%'){
    need(plain(e.b)&&e.b.k==='num'&&e.b.v>0n&&(e.b.v&(e.b.v-1n))===0n,
      'Expected a final remainder by a positive power of two');
    modulus=e.b.v;e=e.a;
  }
  const [result]=read(e,env);
  const signed=result.lo<0n&&modulus!==1n;
  const exact=exactWidth(result.lo,result.hi),remainderBits=modulus&&bitlength(modulus-1n);
  // A negative dividend uses a truncating (not Euclidean) remainder in Raptor.
  // Preserve the dividend sign exactly; a nonnegative dividend needs only low bits.
  const bits=modulus==null?exact:Math.max(1,remainderBits+Number(signed));
  const cap=modulus!=null&&!signed?bits:exact;
  need(bits<=MAX_BITS&&cap<=MAX_BITS,'Expected an output and needed exact sign at most 128 bits wide');
  const lines=[],names=new Map(),wires=[],constantPlans=[],stats={adds:0,subs:0,multipliers:0,shifts:0};
  const width=n=>'['+(n-1)+':0]';
  const constant=(n,w)=>w+"'d"+BigInt.asUintN(w,n);
  // Each wire is no wider than needed to represent its independently checked
  // interval, or the final ring. Operands are explicitly extended/truncated,
  // so Verilog signedness and expression sizing do not infer our semantics.
  function resize(v,w) {
    if(v.constant!=null)return constant(v.constant,w);
    if(v.bits===w)return v.name;
    if(v.bits>w)return v.name+'['+(w-1)+':0]';
    const sign=v.signed?v.name+'['+(v.bits-1)+']':"1'b0";
    return '{{'+(w-v.bits)+'{'+sign+'}}, '+v.name+'}';
  }
  function emit(node){
    if(node.constant!=null)return {constant:node.constant};
    if(node.port)return {name:node.port,bits:node.bits,signed:node.signed};
    if(names.has(node))return names.get(node);
    const bits=Math.min(cap,exactWidth(node.lo,node.hi)), signed=node.lo<0n;
    const a=emit(node.a),b=emit(node.b),name='w'+names.size;
    let expression=resize(a,bits)+' '+node.op+' '+resize(b,bits);
    // Canonical signed digits are a verified candidate generator, not a
    // heuristic equality test. A two-term plan trades a multiplier for at
    // most two full-width add/sub operations; dense constants retain the multiplier.
    if(node.op==='*'){
      const k=node.a.constant??node.b.constant;
      const digits=k==null?[]:signedDigits(k,bits);
      // A two-term small coefficient normally maps to one 16x16 DSP.
      // Keep it unless the constant would span multiple signed DSP limbs.
      const magnitude=k==null?0n:(k<0n?-k:k);
      if(k!=null&&(digits.length<=1||digits.length<=2&&bitlength(magnitude)>16)){
        const other=node.a.constant!=null?b:a, otherNode=node.a.constant!=null?node.b:node.a, x=resize(other,bits);
        const upper=digits.at(-1), lower=digits[0];
        // If the shift lies above the entire exact operand, then
        // -x mod 2^h gives the low field. Its borrow is exactly x>0:
        // split high decrement and low negate so no full-width carry
        // chain crosses the gap. The signed-digit certificate already
        // proves the requested multiplier equals 2^h-1 mod 2^bits.
        const split=digits.length===2&&lower.shift===0&&lower.sign===-1&&
          upper.sign===1&&upper.shift<bits&&other.name!=null&&
          other.bits>=exactWidth(otherNode.lo,otherNode.hi)&&
          upper.shift>=Math.max(1,exactWidth(-otherNode.hi,-otherNode.lo))&&upper.shift>other.bits;
        if(split){
          const lowBits=exactWidth(-otherNode.hi,-otherNode.lo), highBits=bits-upper.shift;
          const low=name+'_lo',high=name+'_hi',positive=name+'_pos';
          lines.push('    wire '+width(lowBits)+' '+low+' = '+constant(0n,lowBits)+' - '+resize(other,lowBits)+';');
          const posExpr=other.signed?'(!'+other.name+'['+(other.bits-1)+'] && (|'+other.name+'))':'(|'+other.name+')';
          lines.push('    wire [0:0] '+positive+' = '+posExpr+';');
          lines.push('    wire '+width(highBits)+' '+high+' = '+resize(other,highBits)+' - '+resize({name:positive,bits:1,signed:false},highBits)+';');
          expression='{'+high+', '+resize({name:low,bits:lowBits,signed:otherNode.hi>0n},upper.shift)+'}';
          stats.subs+=2;
          constantPlans.push({constant:String(k),bits,digits,splitAt:upper.shift,lowBits,highBits});
        }else{
          expression='';
          for(const {shift,sign} of digits.slice().reverse()){
            const term=shift?'('+x+' << '+shift+')':x;
            if(shift)stats.shifts++;
            if(!expression){
              if(sign===1)expression=term;
              else {expression=constant(0n,bits)+' - '+term;stats.subs++;}
            }else{
              expression='('+expression+(sign===1?' + ':' - ')+term+')';
              stats[sign===1?'adds':'subs']++;
            }
          }
          if(!expression)expression=constant(0n,bits);
          constantPlans.push({constant:String(k),bits,digits});
        }
      }else {
        // Signed casts expose sign extension to DSP mapping; output bits
        // agree with unsigned modular multiplication at this width.
        expression='$signed('+resize(a,bits)+') * $signed('+resize(b,bits)+')';
        stats.multipliers++;
      }
    }else stats[node.op==='+'?'adds':'subs']++;
    lines.push('    wire '+width(bits)+' '+name+' = '+expression+';');
    const v={name,bits,signed};
    names.set(node,v);wires.push({name,bits,signed});
    return v;
  }
  let value;
  if(modulus===1n)value=constant(0n,1);
  else{
    const out=emit(result);
    if(modulus!=null&&signed){
      const raw=resize(out,remainderBits),full='dividend';
      lines.push('    wire '+width(cap)+' '+full+' = '+resize(out,cap)+';');
      lines.push('    wire '+width(remainderBits)+' residue = '+raw+';');
      value='{('+full+'['+(cap-1)+'] & (|residue)), residue}';
    }else value=resize(out,bits);
  }
  const ports=inputs.map(p=>'input wire '+width(p.bits)+' '+p.port);
  // Signed input/output bit patterns use two's complement; no implicit
  // signedness is used in the internal datapath.
  const code=[
    '// Full-domain integer ring datapath. Two\'s complement signed ports.',
    'module raptor_core(input wire clk, '+ports.join(', ')+', output reg '+width(bits)+' result);',
    ...lines,'    always @(posedge clk) result <= '+value+';','endmodule',''
  ].join('\n');
  return {code,backend:'ring-polynomial',inputs,bits,signed,ranges,modulus:modulus?.toString(),
    minimumBeforeRemainder:String(result.lo),maximumBeforeRemainder:String(result.hi),
    exactSignBits:modulus!=null&&signed?cap:undefined,wires,stats,constantPlans,latency:1};
}
module.exports=lower;
module.exports.moments=moments;
module.exports.affinePower=affinePower;
module.exports.signedDigits=signedDigits;
