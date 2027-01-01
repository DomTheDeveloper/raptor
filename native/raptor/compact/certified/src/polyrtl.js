'use strict';
// A full-domain, unsigned datapath. The checked source uses unbounded
// integers. Only + and * move across a final power-of-two remainder.
// See proofs/multirom/Polynomial.lean for the algebra and bit widths.
function need(ok,why='Expected a pure natural polynomial with fixed ranges'){
  if(!ok)throw Error(why);
}
function plain(x){
  return x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&
    !x.act&&!x.path&&!x.hands&&!x.rc&&!x.counts&&!x.view;
}
function unbounded(s){
  return plain(s)&&s.type==='int'&&(!s.declaration||s.declaration==='int')&&
    !s.nonzero&&!s.domain&&s.floor==null&&s.ceiling==null;
}
function lower(f){
  need(unbounded(f)&&f.mode==='finite'&&!f.unit&&!f.maybe&&!f.service&&!f.deep&&
    !f.externalIO&&!f.fields&&!f.gives&&!f.resources&&!f.probe&&!f.risky&&
    !f.failures.length&&!f.requires.length&&!f.assertions.length&&!f.when&&
    !f.pacts?.length&&f.params.length,'Expected one total unsigned scalar function');
  const env=new Map(),mutable=new Set(),ranges=[];
  const inputs=f.params.map((p,i)=>{
    need(plain(p)&&p.type==='int'&&!p.changed&&!p.out&&!p.nonzero&&
      p.floor==null&&p.ceiling==null&&!env.has(p.name)&&/^u(8|16|32|64|128)$/.test(p.declaration),
      'Each input must be a full-domain unsigned integer');
    const bits=Number(p.declaration.slice(1)),port='x'+i;
    need(p.domain?.[0]===0n&&p.domain[1]===(1n<<BigInt(bits))-1n);
    env.set(p.name,[{port,hi:p.domain[1]}]);
    return {name:p.name,port,bits};
  });
  // Every coefficient is a DAG of nonnegative constants and input data.
  // Its maximum occurs when all ports are high. Bound compiler work even
  // for repeated squaring of earlier locals.
  let nodes=0;
  function bounded(n){
    need(typeof n==='bigint'&&n>=0n&&n<(1n<<4096n),'Natural coefficient exceeds the 4096-bit limit');
    return n;
  }
  const literal=n=>({constant:bounded(n),hi:n});
  const zero=literal(0n),one=literal(1n);
  function op(k,a,b){
    if(k==='+'){
      if(a.constant===0n)return b;
      if(b.constant===0n)return a;
    }else{
      if(a.constant===0n||b.constant===0n)return zero;
      if(a.constant===1n)return b;
      if(b.constant===1n)return a;
    }
    const hi=bounded(k==='+'?a.hi+b.hi:a.hi*b.hi);
    if(a.constant!=null&&b.constant!=null)return literal(hi);
    need(++nodes<=512,'Polynomial datapath exceeds the operation limit');
    return {op:k,a,b,hi};
  }
  // Low coefficient first. Degree is restricted only in the induction
  // variable. Products such as (x+i)*(y+i) are permitted.
  function read(e,scope){
    need(plain(e));
    if(e.k==='num')return [literal(e.v)];
    if(e.k==='name'){
      need(scope.has(e.name),'Loop contributions must be independent of all updated accumulators');
      return scope.get(e.name);
    }
    need(e.k==='binary'&&(e.op==='+'||e.op==='*'));
    const a=read(e.a,scope),b=read(e.b,scope);
    if(e.op==='+')return Array.from({length:Math.max(a.length,b.length)},
      (_,i)=>op('+',a[i]||zero,b[i]||zero));
    need(a.length+b.length<=4,'Loop index degree exceeds two');
    const out=Array(a.length+b.length-1).fill(zero);
    for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)
      out[i+j]=op('+',out[i+j],op('*',a[i],b[j]));
    return out;
  }
  function bind(s,scope){
    need(unbounded(s)&&(s.k==='let'||s.k==='var')&&!scope.has(s.name));
    scope.set(s.name,read(s.e,scope));
  }
  function fold(loop){
    need(plain(loop)&&!loop.from&&!env.has(loop.name)&&Number.isSafeInteger(loop.count)&&loop.count>=0);
    const start=bounded(loop.start),n=BigInt(loop.count);
    const triangle=n*(n-1n)/2n,squares=n*(n-1n)*(2n*n-1n)/6n;
    const moments=[n,start*n+triangle,start*start*n+2n*start*triangle+squares];
    const scope=new Map(env),updates=new Map();
    // Remove every target before reading *any* contribution, including a
    // local alias. This also excludes order-dependent recurrences.
    for(const s of loop.body)if(s.k==='set'){
      need(mutable.has(s.name)&&scope.delete(s.name),'Expected one update per independent accumulator');
    }
    scope.set(loop.name,[zero,one]);
    for(const s of loop.body){
      if(s.k!=='set'){
        need(!env.has(s.name));
        bind(s,scope);
        continue;
      }
      const e=s.e,uses=x=>plain(x)&&x.k==='name'&&x.name===s.name;
      need(plain(s)&&plain(e)&&e.k==='binary'&&e.op==='+'&&(uses(e.a)||uses(e.b)));
      const p=read(uses(e.a)?e.b:e.a,scope);
      const total=p.reduce((sum,c,i)=>op('+',sum,op('*',c,literal(moments[i]))),zero);
      updates.set(s.name,[op('+',env.get(s.name)[0],total)]);
    }
    need(updates.size);
    for(const [name,result] of updates)env.set(name,result);
    ranges.push({start:String(start),count:loop.count,moments:moments.map(String)});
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
    modulus=e.b.v;
    e=e.a;
  }
  const [result]=read(e,env);
  const bits=(modulus==null?result.hi:modulus-1n).toString(2).length;
  need(bits<=128,'Expected an unsigned output at most 128 bits wide');
  const width='['+(bits-1)+':0]',lines=[],names=new Map();
  // The port number, never its source spelling, is used as an identifier.
  // Sized unsigned wires explicitly truncate or zero-extend each operand.
  function emit(node){
    if(node.constant!=null)return bits+"'d"+BigInt.asUintN(bits,node.constant);
    if(names.has(node))return names.get(node);
    const rhs=node.port||emit(node.a)+' '+node.op+' '+emit(node.b);
    const name='w'+names.size;
    names.set(node,name);
    lines.push('    wire '+width+' '+name+' = '+rhs+';');
    return name;
  }
  const value=emit(modulus===1n?zero:result);
  const ports=inputs.map(p=>'input wire ['+(p.bits-1)+':0] '+p.port);
  const code=[
    '// Unsigned polynomial datapath. One result per rising edge.',
    'module raptor_core(input wire clk, '+ports.join(', ')+', output reg '+width+' result);',
    ...lines,
    '    always @(posedge clk) result <= '+value+';',
    'endmodule',''
  ].join('\n');
  return {code,backend:'polynomial',inputs,bits,ranges,modulus:modulus?.toString(),
    maximumBeforeRemainder:String(result.hi),latency:1};
}
module.exports=lower;
