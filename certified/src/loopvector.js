'use strict';
// Turn a checked, read-only for loop into a graph of independent lane
// expressions and associative reductions. Build the entire graph (including
// tail and result) before writing anything to the native backend.
const miss = Symbol('not a vectorizable loop');
function need(test) { if (!test) throw miss; }
const min = (a,b) => a < b ? a : b, max = (a,b) => a > b ? a : b;
const max16 = 32767n, max32 = 2147483647n, max64 = 9223372036854775807n;
// A private lane bound, never a change to the int[] ABI. A 12-bit signed
// value leaves room to accumulate 511 squared terms in a signed 32-bit lane.
const bias = 1n<<11n;
const magnitude = a => max(-a.lo, a.hi);
const plain = t => t && !t.flow && !t.num && !t.wraps && !t.within &&
  !t.fit && !t.check && !t.act && !t.nonzero && !t.auto && !t.path;
const ref = (e,name) => plain(e) && e.k === 'name' && e.name === name;
const scalar = s => plain(s) && s.type === 'int' && !s.domain &&
  s.floor == null && s.ceiling == null && (!s.declaration || s.declaration === 'int');
const literal = v => ({op:'value', id:String(v), lo:v, hi:v});
const leaf = (id,lo,hi) => ({op:'value',id,lo,hi});
const zero = literal(0n);
function select(test, yes, no) {
  if (yes === no) return yes;
  return {op:'select', args:[test,yes,no], lo:min(yes.lo,no.lo), hi:max(yes.hi,no.hi)};
}

// Every node must be total even on inactive lanes. Range analysis ignores
// path refinements on purpose. In particular a guard cannot justify division.
function binary(op,a,b) {
  let lo, hi;
  switch (op) {
    case '+': lo=a.lo+b.lo; hi=a.hi+b.hi; break;
    case '-': lo=a.lo-b.hi; hi=a.hi-b.lo; break;
    case '*': {
      const ends=[a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi];
      lo=ends.reduce(min); hi=ends.reduce(max); break;
    }
    case '/': case '%': {
      need(b.lo === b.hi && b.lo > 0n);
      const d=b.lo;
      lo=op==='/' ? a.lo/d : max(1n-d,min(a.lo,0n));
      hi=op==='/' ? a.hi/d : min(d-1n,max(a.hi,0n));
      break;
    }
    case 'min': lo=min(a.lo,b.lo); hi=min(a.hi,b.hi); break;
    case 'max': lo=max(a.lo,b.lo); hi=max(a.hi,b.hi); break;
    case 'and': return select(a,b,zero);
    case 'or': return select(a,a,b);
    case '==': case '!=': case '<': case '<=': case '>': case '>=':
      lo=0n; hi=1n; break;
    default: throw miss;
  }
  // Reject immediately so chains of repeated squarings never construct
  // arbitrarily large analysis integers.
  need(lo>=-max64 && hi<=max64);
  return {op,args:[a,b],lo,hi};
}

function analyze(fn,env,functions) {
  need(scalar(fn) && !fn.service && !fn.fields && !fn.maybe && !fn.externalIO && !fn.deep);
  const index=fn.body.findIndex(s=>s.k==='for'||s.k==='while');
  need(index>0 && index===fn.body.length-2);
  const loop=fn.body[index], ret=fn.body.at(-1);
  need(plain(loop) && plain(ret) && ret.k==='return');
  let source=loop.from, ordinal=null, prefix=fn.body.slice(0,index), body=loop.body;
  // Sugar lowers enumerate and range(len(array)) to a counter. Match the
  // executable condition and update, not merely metadata about the loop.
  const op=(e,k)=>plain(e)&&e.k==='binary'&&e.op===k;
  const numeral=(e,n)=>plain(e)&&e.k==='num'&&e.v===n;
  const lengthOf=e=>plain(e)&&e.k==='call'&&e.name==='len'&&
    e.args.length===1&&plain(e.args[0])&&e.args[0].k==='name' ? e.args[0].name : null;
  if(loop.k==='while') {
    const init=prefix.pop(), step=body.at(-1);
    ordinal=init?.name;
    need(scalar(init)&&init.k==='var'&&init.counts&&numeral(init.e,0n)&&
      op(loop.e,'<')&&ref(loop.e.a,ordinal)&&
      (source=lengthOf(loop.e.b))&&
      plain(step)&&step.k==='set'&&step.name===ordinal&&
      op(step.e,'+')&&ref(step.e.a,ordinal)&&numeral(step.e.b,1n));
    body=body.slice(0,-1);
  } else {
    need(source && !loop.at);
  }
  const data=env.get(source);
  need(data?.size && !data.own);
  // The maximum admitted array length can be smaller than the dynamic
  // host bound. Use it to constrain index and accumulator width.
  const cap=min(max32,data.size.hi??max32);
  need(cap>=0n);
  const size=leaf('lvN',0n,cap);
  const scope=new Map(), states=new Map(), outer=new Map(), arrays=new Map();
  const element=(v,name)=>{
    // Concrete, read-only entry ABIs only. A helper's template storage
    // width may be different at a call site and is not accepted here.
    const input=/^(u?)int(8|16|32|64)_t$/.exec(v?.type);
    need(input&&v.size&&!v.own);
    const full=1n<<BigInt(input[2]), lo=input[1]?0n:-full/2n, hi=lo+full-1n;
    const p=fn.params.find(p=>p.name===name);
    if(p&&!p.cells&&!p.grid&&/^int\[\d+\]$/.test(p.type)&&v.type==='int64_t')
      return {op:'element',data:v,lo:-bias,hi:bias-1n,guarded:true};
    need(p&&(/^text(\[\d+\])?$/.test(p.type)&&v.type==='uint8_t' ||
      /^int\[\d+\]$/.test(p.type)&&p.cells?.domain?.[0]>=lo&&p.cells.domain[1]<=hi));
    const range=/^text/.test(p.type)?[lo,hi]:p.cells.domain;
    return {op:'element',data:v,lo:range[0],hi:range[1]};
  };
  for (const p of fn.params) {
    need(plain(p) && !p.changed && !p.out && !p.cells?.num);
    const v=env.get(p.name);
    if(v?.size) {
      arrays.set(p.name,element(v,p.name));
    } else {
      need(p.type==='int' && v && typeof v.lo==='bigint' && typeof v.hi==='bigint' && v.lo<=v.hi);
      scope.set(p.name,leaf(v.id,v.lo,v.hi));
    }
  }
  need(arrays.has(source) && (ordinal||loop.name!==source)&& !(ordinal&&scope.has(ordinal)));
  // Track every secondary stream that a graph actually reads. The native
  // call rejects shorter streams before issuing a full-width load.
  const reads=new Set();
  const iterationName=ordinal||loop.name;
  const position={op:'position',lo:0n,hi:max(0n,cap-1n)};
  // Resolve scalar callbacks on the checked graph. Bind arguments once,
  // including captures. A callee cannot see the caller's arrays or locals.
  // Every operation must remain total even for lanes masked by a filter.
  const helpers=new Map(functions.map(f=>[f.name,f]));
  const visiting=new Set([fn]);
  let fuel=1024;
  function callback(e,vars) {
    const f=helpers.get(e.name);
    need(f&&!visiting.has(f)&&f.mode==='finite'&&!f.service&&!f.deep&&
      !f.unit&&!f.maybe&&!f.externalIO&&!f.fields&&!f.gives&&!f.when&&
      !f.requires?.length&&!f.assertions?.length&&!f.demands?.length&&
      !f.failures?.length&&!f.effectContract?.inferred?.length&&
      f.params.length===e.args.length&&f.body.length===1&&
      f.params.every(p=>scalar(p)&&!p.changed&&!p.out));
    const body=f.body[0];
    need(plain(body));
    const bound=new Map(f.params.map((p,i)=>[p.name,expr(e.args[i],vars)]));
    visiting.add(f);
    let result;
    if (f.bool) {
      // Boolean results are lowered to two exact integer exits.
      const exit=(arm,n)=>arm?.length===1&&plain(arm[0])&&
        arm[0].k==='return'&&numeral(arm[0].e,n);
      need(plain(f)&&body.k==='if'&&exit(body.yes,1n)&&exit(body.no,0n));
      result=expr(body.e,bound);
      need(result.lo>=0n&&result.hi<=1n);
    } else {
      need(scalar(f)&&body.k==='return');
      result=expr(body.e,bound);
    }
    visiting.delete(f);
    return result;
  }
  function expr(e,vars) {
    need(plain(e));
    if(visiting.size>1)need(--fuel>=0);
    if (e.k==='num') return literal(e.v);
    if (e.k==='name') { need(vars.has(e.name)); return vars.get(e.name); }
    if (visiting.size===1&&lengthOf(e)===source) return size;
    if (e.k==='index') {
      need(visiting.size===1);
      need(ordinal&&vars.get(ordinal)===position&&ref(e.index,ordinal)&&!e.more&&!e.check);
      need(arrays.has(e.name));
      reads.add(e.name);
      return arrays.get(e.name);
    }
    if (e.k==='call' && ['min','max'].includes(e.name) && e.args.length===2)
      return binary(e.name,expr(e.args[0],vars),expr(e.args[1],vars));
    if (e.k==='call') return callback(e,vars);
    need(e.k==='binary' || e.k==='logic');
    const left=expr(e.a,vars);
    if (e.op==='!='&&numeral(e.b,0n)&&e.a.k==='call'&&helpers.get(e.a.name)?.bool)
      return left;
    return binary(e.op,left,expr(e.b,vars));
  }
  function define(s,vars) {
    need(['let','var'].includes(s.k) && scalar(s) &&  !arrays.has(s.name) &&
      s.name!==iterationName && !vars.has(s.name) && !states.has(s.name));
    vars.set(s.name,expr(s.e,vars));
  }
  for (const s of prefix) {
    define(s,scope);
    if (s.k==='var') outer.set(s.name,scope.get(s.name));
  }
  // Remove all loop-carried variables from the expression scope up front.
  // They may occur only as the single state operand of their own reduction.
  function writes(body) {
    for (const s of body) {
      if (s.k==='if') { writes(s.yes); writes(s.no); }
      if (s.k==='set' && outer.has(s.name) && !states.has(s.name)) {
        states.set(s.name,{id:'lvAcc'+states.size,init:outer.get(s.name),terms:[]});
        scope.delete(s.name);
      }
    }
  }
  writes(body);
  need(states.size && !scope.has(iterationName) && !states.has(iterationName));
  const reductions=[...states.values()];
  function update(name,op,value,mask) {
    const state=states.get(name);
    need(!state.op || state.op===op);
    state.op=op;
    // For extrema the seed is idempotent. An inactive lane may contribute
    // another copy of it since the overall fold already contains it.
    state.seed=op==='+' ? zero : state.init;
    state.terms.push(mask ? select(mask,value,state.seed) : value);
  }
  function reduce(s,vars,mask) {
    const e=s.e;
    need(plain(e));
    const call=e.k==='call' && ['min','max'].includes(e.name) && e.args.length===2;
    need(call || e.k==='binary' && ['+','-'].includes(e.op));
    const [a,b]=call ? e.args : [e.a,e.b];
    const left=ref(a,s.name);
    need(left || e.op!=='-' && ref(b,s.name));
    const v=expr(left?b:a,vars);
    update(s.name,call?e.name:'+',e.op==='-'?binary('-',zero,v):v,mask);
  }
  // Also recognize "if candidate < low: low = candidate" and its dual.
  function extreme(s,vars,mask) {
    const e=s.e,t=s.yes[0];
    if (s.no.length || s.yes.length!==1 || !plain(t) || t.k!=='set' ||
        !states.has(t.name) || !plain(e) || e.k!=='binary' ||
        !['<','<=','>','>='].includes(e.op)) return false;
    const left=ref(e.a,t.name), other=left?e.b:e.a;
    if ((!left && !ref(e.b,t.name)) || t.e.k!=='name' || !ref(other,t.e.name)) return false;
    update(t.name,(e.op[0]==='<')===left?'max':'min',expr(t.e,vars),mask);
    return true;
  }
  const both=(mask,test)=>mask ? binary('and',mask,test) : test;
  function visit(body,vars,mask) {
    for (const s of body) {
      need(plain(s));
      if (s.k==='if') {
        if (extreme(s,vars,mask)) continue;
        const test=expr(s.e,vars), yes=new Map(vars), no=new Map(vars);
        visit(s.yes,yes,both(mask,test));
        visit(s.no,no,both(mask,binary('==',test,zero)));
        // Branch-local bindings die here. Join any live iteration-local
        // updates with a lane select, including conditional expressions.
        for (const name of vars.keys()) vars.set(name,select(test,yes.get(name),no.get(name)));
      } else if (s.k==='set') {
        if (states.has(s.name)) reduce(s,vars,mask);
        else {
          need(vars.has(s.name) && !scope.has(s.name) && s.name!==iterationName);
          vars.set(s.name,expr(s.e,vars));
        }
      } else define(s,vars);
    }
  }
  if(!ordinal)reads.add(source);
  visit(body,new Map(scope).set(iterationName,ordinal?position:arrays.get(source)),null);
  let largest=0n, step=0n;
  const seen=new Set();
  function inspect(v) {
    if (seen.has(v)) return;
    seen.add(v);
    largest=max(largest,magnitude(v));
    for (const a of v.args||[]) inspect(a);
  }
  const finish=new Map(scope);
  for (const [name,r] of states) {
    need(r.op);
    inspect(r.seed);
    r.terms.forEach(inspect);
    let lo=r.init.lo, hi=r.init.hi;
    if (r.op==='+') {
      // Sum absolute bounds on *all* writes. This also bounds any subset
      // of writes, including partial totals formed in a different order.
      const bound=r.terms.reduce((sum,v)=>sum+magnitude(v),0n);
      step=max(step,bound);
      lo-=cap*bound; hi+=cap*bound;
    } else {
      for (const v of r.terms) { lo=min(lo,v.lo); hi=max(hi,v.hi); }
    }
    need(lo>=-max64 && hi<=max64);
    finish.set(name,leaf(r.id,lo,hi));
  }
  need(largest<=max64 && step<=max64);
  const bits=largest<=max16 && step<=max16/16n ? 16 :
    largest<=max32 && step<=max32 ? 32 : 64;
  const limit=bits===16 ? max16 : bits===32 ? max32 : max64;
  const blocks=step ? min(4096n,limit/step) : 4096n;
  const result=expr(ret.e,finish);
  // A return cannot refer to the ordinal or load any array element.
  const inputs=[...arrays.values()];
  const guards=[...reads].map(n=>arrays.get(n)).filter(v=>v.guarded).map(v=>v.data);
  return {data,cap,guards,inputs,secondary:[...reads].filter(n=>n!==source).map(n=>arrays.get(n).data),
    reductions,result,bits,lanes:256/bits,blocks};
}

function generate({data,cap,guards,inputs,secondary,reductions,result,bits,lanes,blocks},cli) {
  const lines=[], line=t=>lines.push(t);
  // A failed speculation keeps the original words. The scalar tail can run
  // from index zero, with checked arithmetic and the usual exact GMP retry.
  const checked=guards.length>0;
  const overflow={'+':'add','-':'sub','*':'mul'};
  function check(indent,op,a,b,id) {
    line(indent+'if (__builtin_'+overflow[op]+'_overflow('+a+', '+b+', &'+id+')) return false;');
  }
  // Emit each graph node once per evaluation, not once per use. All scalar
  // intermediates use int64_t. Vector comparisons need normalization to 1.
  function evaluator(indent,vector=false) {
    const ids=new Map(), type=vector?'LvVec':'int64_t';
    const splat=id=>vector?'(LvVec{} + int'+bits+'_t('+id+'))':'int64_t('+id+')';
    function value(v) {
      if (ids.has(v)) return ids.get(v);
      const args=(v.args||[]).map(value), [a,b,c]=args, op=v.op;
      let rhs;
      if (op==='element') {
        if (vector) {
          const tag='lvRaw'+ids.size, alias='LvInput'+ids.size, ty=v.data.type;
          line(indent+'using '+alias+' = '+ty+' __attribute__((vector_size('+lanes+' * sizeof('+ty+'))));');
          line(indent+alias+' '+tag+';');
          line(indent+'__builtin_memcpy(&'+tag+', '+v.data.id+' + lvI, sizeof('+tag+'));');
          rhs='__builtin_convertvector('+tag+', LvVec)';
        } else rhs=v.data.id+'[lvI]';
      } else if (op==='position') {
        rhs=vector?'(LvVec{} + int'+bits+'_t(lvI)) + LvVec{'+Array.from({length:lanes},(_,j)=>j).join(',')+'}':'lvI';
      } else if (op==='value') { need(magnitude(v)<=max64); return splat(v.id); }
      else if (op==='select') rhs='('+a+' != 0) ? '+b+' : '+c;
      else if (op==='min' || op==='max') rhs=a+(op==='min'?' < ':' > ')+b+' ? '+a+' : '+b;
      else if (['==','!=','<','<=','>','>='].includes(op))
        rhs='('+a+' '+op+' '+b+')'+(vector?' & 1':'');
      else rhs=a+' '+op+' '+b;
      need(magnitude(v)<=max64);
      const id=(vector?'lvV':'lvS')+ids.size;
      if (!vector&&checked&&overflow[op]) {
        line(indent+type+' '+id+';');
        check(indent,op,a,b,id);
      } else {
        if (!vector&&checked&&(op==='/'||op==='%'))
          line(indent+'if ('+b+' <= 0) return false;');
        line(indent+'const '+type+' '+id+' = '+rhs+';');
      }
      ids.set(v,id);
      return id;
    }
    return value;
  }
  function combine(indent,op,lhs,rhs,tail=false) {
    if (op==='+'&&tail&&checked) check(indent,op,lhs,rhs,lhs);
    else if (op==='+') line(indent+lhs+' += '+rhs+';');
    else line(indent+lhs+' = '+lhs+(op==='min'?' < ':' > ')+rhs+' ? '+lhs+' : '+rhs+';');
  }
  line('// Raptor AVX2 loop vectorizer, '+lanes+' lanes of signed '+bits+'-bit arithmetic.');
  line('const int64_t lvN = '+data.size.id+';');
  if (!cli) {
    line('if (lvN < 0 || lvN > '+cap+') return false;');
    if (inputs.some(v=>v.guarded)) for (const {data:v} of inputs) {
      if (v!==data && v.size.lo!==v.size.hi)
        line('if ('+v.size.id+' < 0 || '+v.size.id+' > '+v.size.hi+') return false;');
      line('if ('+v.size.id+' && !'+v.id+') return false;');
    }
    for(const v of secondary) if(!(v.size.lo>=cap))
      line('if ('+v.size.id+' < lvN) return false;');
  } else need(!secondary.length&&!checked);
  const scalar=evaluator('');
  for (const r of reductions) line('int64_t '+r.id+' = '+scalar(r.init)+';');
  line('int64_t lvI = 0;');
  // Freestanding CLI builds cannot rely on the libgcc CPU detector.
  line('#if !defined(RAPTOR_NO_AVX2) && (defined(__x86_64__) || defined(__i386__)) && (defined(__clang__) || (defined(__GNUC__) && __GNUC__ >= 10))'+(cli?' && defined(__AVX2__)':''));
  // Keep the same per-lane accumulation bound when the CPU doubles
  // the lane count. A wide build needs hardware support at compile time.
  // Other builds keep the existing AVX2 dispatch and scalar remainder.
  function vectorPath(wide) {
    lanes=(wide?512:256)/bits;
    line('if (lvN >= '+lanes+(wide||cli?'':' && __builtin_cpu_supports("avx2")')+') {');
    line(wide?'    [&]() {':'    [&]() __attribute__((target("avx2"))) {');
    if (checked) {
      // Unsigned bias maps the assumed range exactly to [0, 2*bias).
      // OR preserves every out-of-range bit, including at INT64_MIN/MAX.
      // Check only the complete vector prefix and do so before narrowing.
      line('        uint64_t lvSeen = 0;');
      line('        for (int64_t i = 0; i < lvN / '+lanes+' * '+lanes+'; ++i) {');
      for(const v of guards)
        line('            lvSeen |= uint64_t('+v.id+'[i]) + '+bias+'ULL;');
      line('        }');
      line('        if (lvSeen >= '+(2n*bias)+'ULL) return;');
    }
    line('        using LvVec = int'+bits+'_t __attribute__((vector_size('+(wide?64:32)+')));');
    line('        while (lvN - lvI >= '+lanes+') {');
    line('            const int64_t count = (lvN - lvI) / '+lanes+';');
    line('            const int64_t stop = lvI + '+lanes+' * (count < '+blocks+' ? count : '+blocks+');');
    for (const r of reductions)
      line('            LvVec '+r.id+'Vec = LvVec{}'+(r.op==='+'?'':' + int'+bits+'_t('+r.id+')')+';');
    line('            for (; lvI < stop; lvI += '+lanes+') {');
    const vector=evaluator('                ',true);
    for (const r of reductions) for (const v of r.terms)
      combine('                ',r.op,r.id+'Vec',vector(v));
    line('            }');
    line('            for (int j = 0; j < '+lanes+'; ++j) {');
    for (const r of reductions) combine('                ',r.op,r.id,r.id+'Vec[j]');
    line('            }');
    line('        }');
    line('    }();');
    line('}');
  }
  line('#if defined(__AVX512BW__) && defined(__AVX512DQ__) && defined(__AVX512VL__) && !defined(RAPTOR_NO_AVX512) && defined(RAPTOR_VECTOR_BITS) && RAPTOR_VECTOR_BITS == 512');
  vectorPath(true);
  line('#else');
  vectorPath(false);
  line('#endif');
  line('#endif');
  line('for (; lvI < lvN; ++lvI) {');
  const tail=evaluator('    ');
  for (const r of reductions) for (const v of r.terms)
    combine('    ',r.op,r.id,tail(v),true);
  line('}');
  line('const int64_t foldResult = '+scalar(result)+';');
  return lines;
}

module.exports=function loopVector(fn,env,emit,cli=false,functions=[]) {
  let lines;
  try { lines=generate(analyze(fn,env,functions),cli); }
  catch (e) { if (e===miss) return false; throw e; }
  lines.forEach(emit);
  return true;
};
