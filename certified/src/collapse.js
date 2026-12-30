'use strict';
// Closed sums of affine increments and one-pass evaluation of independent
// folds. The matcher consumes the *whole* checked body. Only exact, total
// integer arithmetic and unbounded local stores may disappear. See
// proofs/fusion/Collapse.lean for the identities and accumulator bounds.
const {literal}=require('./width');
const MIN=-(1n<<63n),MAX=(1n<<63n)-1n;
const skip=Symbol('keep original loops');
const need=b=>{if(!b)throw skip};
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&!x.act&&!x.path;
const free=x=>plain(x)&&x.type==='int'&&x.declaration==='int'&&!x.nonzero&&!x.domain&&
  x.floor==null&&x.ceiling==null&&x.low==null&&x.high==null;
const ref=(x,n)=>plain(x)&&x.k==='name'&&x.name===n;
const op=(x,k)=>plain(x)&&x.k==='binary'&&x.op===k;
const constant=v=>{
  need(typeof v==='bigint'&&MIN<=v&&v<=MAX);
  return {lo:v,hi:v,id:literal(v)};
};
const zero=constant(0n),one=constant(1n);
const is=(x,v)=>x.lo===v&&x.hi===v;

// Bounds are for successful executions. A possible overflow in straight-line
// code retries the untouched function with GMP. No per-element retries or
// speculative narrowing inside a fused scan.
function builder(lines,cli){
  let serial=0,nodes=0;
  function calc(k,a,b,row=false){
    if(k==='+'&&is(a,0n))return b;
    if(k!=='*'&&is(b,0n))return a;
    if(k==='*'){
      if(is(a,0n)||is(b,0n))return zero;
      if(is(a,1n))return b;
      if(is(b,1n))return a;
    }
    let lo,hi;
    if(k==='+'){lo=a.lo+b.lo;hi=a.hi+b.hi}
    else if(k==='-'){lo=a.lo-b.hi;hi=a.hi-b.lo}
    else{
      need(k==='*');
      const ends=[a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi];
      lo=ends.reduce(min);hi=ends.reduce(max);
    }
    if(lo===hi)return constant(lo);
    const rhs='('+a.id+' '+k+' '+b.id+')';
    if(row){need(MIN<=lo&&hi<=MAX);return {lo,hi,id:rhs}}
    const id='closed'+serial++;
    if(MIN<=lo&&hi<=MAX)lines.push('const int64_t '+id+' = '+rhs+';');
    else{
      need(!cli&&lo<=MAX&&hi>=MIN);
      const name={'+':'add','-':'sub','*':'mul'}[k];
      lines.push('int64_t '+id+';',
        'if (__builtin_'+name+'_overflow('+a.id+', '+b.id+', &'+id+')) return false;');
    }
    return {lo:max(MIN,lo),hi:min(MAX,hi),id};
  }
  // Affine forms are coefficient pairs [slope, intercept]. For a product,
  // one slope must vanish. A constant on either side can be a parameter.
  function read(e,scope,index=null,row=false){
    need(++nodes<=256&&plain(e));
    if(e.k==='num')return [zero,constant(e.v)];
    if(e.k==='name'){
      if(index!==null&&e.name===index)return [one,zero];
      const v=scope.get(e.name);
      need(v&&!v.size&&v.lo>=MIN&&v.lo<=v.hi&&v.hi<=MAX);
      return [zero,v];
    }
    need(e.k==='binary'&&['+','-','*'].includes(e.op));
    const [a,b]=read(e.a,scope,index,row),[c,d]=read(e.b,scope,index,row);
    if(e.op!=='*')return [calc(e.op,a,c,row),calc(e.op,b,d,row)];
    need(is(a,0n)||is(c,0n));
    return [is(a,0n)?calc('*',b,c,row):calc('*',a,d,row),calc('*',b,d,row)];
  }
  return {calc,read,value:(e,scope,row=false)=>read(e,scope,null,row)[1]};
}

function update(s,locals){
  need(plain(s)&&s.k==='set'&&locals.has(s.name));
  const k=s.e.op;
  need(op(s.e,'+')||op(s.e,'-'));
  if(ref(s.e.a,s.name))return [k,s.e.b];
  need(k==='+'&&ref(s.e.b,s.name));
  return [k,s.e.a];
}

// The sugar pass represents a dynamic range as a counter and a while.
// Check the actual condition and advance even when counter metadata exists.
function collapse(loop,counter,locals,env,build,lines,cli){
  const {calc,read,value}=build;
  let start,n,index,body=loop.body;
  if(counter){
    index=counter.name;
    const step=body.at(-1);
    need(loop.k==='while'&&op(loop.e,'<')&&ref(loop.e.a,index)&&
      plain(step)&&step.k==='set'&&step.name===index&&op(step.e,'+')&&
      ref(step.e.a,index)&&plain(step.e.b)&&step.e.b.k==='num'&&step.e.b.v===1n);
    body=body.slice(0,-1);
    start=value(counter.e,env);
    const stop=value(loop.e.b,env),hi=max(0n,stop.hi-start.lo);
    lines.push('const __int128_t distance = __int128_t('+stop.id+') - '+start.id+';');
    if(hi>MAX){need(!cli);lines.push('if (distance > INT64_MAX) return false;')}
    lines.push('const int64_t trips = distance > 0 ? int64_t(distance) : 0;');
    n={id:'trips',lo:0n,hi:min(MAX,hi)};
  }else{
    need(loop.k==='for'&&!loop.from&&Number.isSafeInteger(loop.count)&&loop.count>=0);
    index=loop.name;
    start=constant(loop.start);
    n=constant(BigInt(loop.count));
  }
  need(body.length>0&&!locals.has(index)&&!env.has(index));
  const results=new Map();
  let sum;
  function sumIndices(){
    if(sum)return sum;
    if(!counter)return sum=constant(n.hi*start.hi+n.hi*(n.hi-1n)/2n);
    // n*(n-1) fits unsigned 64 bits through n=2^32, and half
    // fits signed 64. Treat the empty range separately.
    if(n.hi>4294967296n){need(!cli);lines.push('if (trips > INT64_C(4294967296)) return false;')}
    const cap=min(n.hi,4294967296n);
    lines.push('const int64_t triangle = trips ? int64_t(uint64_t(trips) * uint64_t(trips-1) / 2) : 0;');
    return sum=calc('+',calc('*',start,n),{id:'triangle',lo:0n,hi:cap*(cap-1n)/2n});
  }
  for(const s of body){
    const [k,e]=update(s,locals);
    need(!results.has(s.name));
    const [a,b]=read(e,env,index);
    const linear=is(a,0n)?zero:calc('*',a,sumIndices());
    results.set(s.name,calc(k,locals.get(s.name),calc('+',linear,calc('*',b,n))));
  }
  return results;
}

// Each source fold owns one accumulator. Initializers read only immutable
// inputs. No fold can read another's result or write the input. Check a
// common length bound covering *every prefix* of each signed sum, then use
// 32-bit block subtotals when 4096 contributions provably fit.
function fuse(loops,locals,env,build,lines,cli){
  const input=env.get(loops[0].from);
  need(input?.size&&!input.own&&/^(u?int)(8|16|32)_t$/.test(input.type));
  const n=input.size.id,results=new Map(),parts=[];
  let cap=cli?2147483647n:input.size.hi;
  for(const loop of loops){
    need(loop.k==='for'&&loop.from===loops[0].from&&loop.body.length===1&&
      !env.has(loop.name)&&!locals.has(loop.name));
    const s=loop.body[0],[k,e]=update(s,locals),initial=locals.get(s.name);
    need(!results.has(s.name));
    const scope=new Map(env).set(loop.name,{id:'item',lo:input.lo,hi:input.hi});
    const x=build.value(e,scope,true);
    const lo=k==='+'?x.lo:-x.hi,hi=k==='+'?x.hi:-x.lo;
    if(lo<0n)cap=min(cap,(initial.lo-MIN)/(-lo));
    if(hi>0n)cap=min(cap,(MAX-initial.hi)/hi);
    const i=parts.length,id='total'+i;
    parts.push({lo,hi,id,initial:initial.id,k,x:x.id});
    results.set(s.name,{id,lo:initial.lo+min(0n,lo)*cap,hi:initial.hi+max(0n,hi)*cap});
  }
  // Do not replace the general fast path if even a single element or
  // the required exact length would always have to retry.
  need(cap>0n&&cap>=input.size.lo);
  const block=parts.every(p=>p.lo*4096n>=-2147483648n&&p.hi*4096n<=2147483647n);
  if(cli)need(cap>=2147483647n);
  else lines.push('if (uint64_t('+n+') > UINT64_C('+cap+')) return false;');
  for(const p of parts)lines.push('int64_t '+p.id+' = '+p.initial+';');
  if(block){
    lines.push('for (int64_t base = 0; base < '+n+';) {',
      '    const int64_t end = '+n+' - base > 4096 ? base + 4096 : '+n+';');
    parts.forEach((_,i)=>lines.push('    int32_t part'+i+' = 0;'));
    lines.push('    for (int64_t pos = base; pos < end; ++pos) {',
      '        const int64_t item = '+input.id+'[pos];');
    parts.forEach((p,i)=>lines.push('        part'+i+' '+p.k+'= int32_t('+p.x+');'));
    lines.push('    }');
    parts.forEach((p,i)=>lines.push('    '+p.id+' += part'+i+';'));
    lines.push('    base = end;','}');
  }else{
    lines.push('for (int64_t pos = 0; pos < '+n+'; ++pos) {',
      '    const int64_t item = '+input.id+'[pos];');
    for(const p of parts)lines.push('    '+p.id+' '+p.k+'= '+p.x+';');
    lines.push('}');
  }
  return results;
}

module.exports=function specialize(fn,env,emit,cli=false){
  if(!free(fn)||fn.mode!=='finite'||fn.service||fn.fields||fn.maybe||fn.deep||
    fn.externalIO||fn.resources||fn.risky||fn.probe||fn.pacts?.length||
    fn.params.some(p=>!plain(p)||p.changed||p.out||p.cells?.num)||
    fn.body.length<3||fn.body.length>20)return false;
  try{
    const locals=new Map(),loops=[],lines=[],build=builder(lines,cli);
    const ret=fn.body.at(-1);
    need(plain(ret)&&ret.k==='return');
    let counter;
    for(const s of fn.body.slice(0,-1)){
      need(plain(s)&&!s.hands&&!s.view);
      if(s.k==='for'||s.k==='while'){loops.push(s);continue}
      need(free(s)&&s.k==='var'&&!env.has(s.name)&&!locals.has(s.name)&&!counter);
      if(s.counts){counter=s;continue}
      // Read initial values before fusing. A read of any accumulator
      // here would introduce an inter-pass dependence.
      locals.set(s.name,build.value(s.e,env));
    }
    need(loops.length&&loops.length<=8&&locals.size);
    if(counter)need(loops.length===1&&fn.body.at(-3)===counter&&fn.body.at(-2)===loops[0]);
    const results=loops.length===1
      ?collapse(loops[0],counter,locals,env,build,lines,cli)
      :fuse(loops,locals,env,build,lines,cli);
    need(results.size===locals.size);
    const result=build.value(ret.e,new Map([...env,...results]));
    emit(loops.length===1?'// Collapsed affine range.':'// Fused independent scans.');
    lines.forEach(emit);
    emit('const int64_t foldResult = '+result.id+';');
    return true;
  }catch(e){
    if(e===skip)return false;
    throw e;
  }
};
