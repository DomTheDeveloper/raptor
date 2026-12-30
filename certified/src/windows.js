'use strict';

// Turn a shift register followed by a sum into independent reads of the same
// text. Peel the first few iterations: only these can observe the initial
// register values. Nothing except the sum may escape the loop.
module.exports=function windows(fn,env,emit,cli=false){
  if(fn.service||fn.fields||fn.type!=='int'||fn.params.length!==1||
     fn.params[0].type!=='text'||fn.body.length<3||fn.body.length>7)return false;
  const loop=fn.body.at(-2),ret=fn.body.at(-1),decls=fn.body.slice(0,-2);
  const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&!x.act;
  function store(s){
    if(s?.k!=='set'||!plain({...s,fit:null}))return false;
    if(!s.fit)return true;
    const range=decls.find(d=>d.name===s.name)?.domain;
    return range&&Array.isArray(s.fit)&&s.fit.every(t=>
      t.k==='under'&&t.limit===range[0]||t.k==='over'&&t.limit===range[1]);
  }
  const literal=e=>plain(e)&&e.k==='num'&&e.v>=0n&&e.v<=65535n;
  const ref=(e,name)=>plain(e)&&e.k==='name'&&e.name===name;
  if(!plain(fn)||!plain(loop)||loop.k!=='for'||loop.from!==fn.params[0].name||
     !plain(ret)||ret.k!=='return'||!plain(ret.e)||ret.e.k!=='name'||
     !decls.every(d=>plain(d)&&d.k==='var'&&d.type==='int'&&
       (d.declaration==='int'||d.domain)&&!d.nonzero&&literal(d.e)))return false;
  const input=env.get(loop.from),sum=ret.e.name,x=loop.name;
  const vars=new Map(decls.map(d=>[d.name,d.e.v]));
  if(!input?.size||input.type!=='uint8_t'||vars.get(sum)!==0n||
     new Set([loop.from,x,...vars.keys()]).size!==decls.length+2)return false;
  vars.delete(sum);
  let [action,...shifts]=loop.body;
  const history=[];
  let flag=null;
  const sets=(s,name)=>store(s)&&s.name===name;
  // A flag assigned 1 or 0 on both arms records the predicate of
  // the previous byte. The inner update sees the old flag.
  if(vars.size===1&&!shifts.length&&action?.k==='if'&&action.yes.length===2&&action.no.length===1){
    const name=vars.keys().next().value,a=action.yes[1],b=action.no[0];
    if(!sets(a,name)||!sets(b,name)||!literal(a.e)||!literal(b.e)||a.e.v!==1n||b.e.v!==0n)return false;
    flag=action.e;
    history.push(name);
    action={...action,yes:[action.yes[0]],no:[]};
  }else{
    let next=x;
    for(const s of shifts.reverse()){
      if(!store(s)||!vars.has(s.name)||history.includes(s.name)||!ref(s.e,next))return false;
      history.push(s.name);
      next=s.name;
    }
    history.reverse();
    if(history.length!==vars.size)return false;
  }
  const width=history.length,inputs=[...history,x],data=input.id,n=input.size.id;
  // A bounded history cell can receive its own initializer, any initializer
  // to its right, then arbitrary bytes (or predicate results for a flag).
  for(const d of decls)if(d.domain){
    if(d.name===sum||d.domain[0]>0n||d.domain[1]<(flag?1n:255n)||
       history.slice(history.indexOf(d.name)).some(k=>vars.get(k)>d.domain[1]))return false;
  }
  // Every term carries an absolute upper bound. Limit all intermediates,
  // including the peeled terms, to keep the narrow reduction exact.
  const term=(code,bound)=>bound<=65535n?{code,bound}:null;
  function value(e,scope){
    if(!plain(e))return null;
    if(literal(e))return term(String(e.v),e.v);
    if(e.k==='name')return scope.get(e.name);
    if(e.k!=='binary')return null;
    const a=value(e.a,scope),b=value(e.b,scope);
    if(!a||!b)return null;
    let bound;
    if(e.op==='+'||e.op==='-')bound=a.bound+b.bound;
    else if(e.op==='*')bound=a.bound*b.bound;
    else if(e.op==='/'&&literal(e.b)&&e.b.v>0n)bound=a.bound/e.b.v;
    else return null;
    return term('('+a.code+' '+e.op+' '+b.code+')',bound);
  }
  // Comparisons are pure and total. Combining their masks eagerly is safe.
  function predicate(e,scope,vector){
    if(!plain(e))return null;
    if(e.k==='logic'&&['and','or'].includes(e.op)){
      const a=predicate(e.a,scope,vector),b=predicate(e.b,scope,vector);
      return a&&b?'('+a+(e.op==='and'?' & ':' | ')+b+')':null;
    }
    if(e.k!=='binary'||!['==','!=','<','<=','>','>='].includes(e.op))return null;
    if(vector){
      const byte=t=>literal(t)?t.v<=255n:plain(t)&&t.k==='name'&&scope.has(t.name);
      if(!byte(e.a)||!byte(e.b)||e.a.k===e.b.k&&e.a.k==='num')return null;
    }
    const a=value(e.a,scope),b=value(e.b,scope);
    return a&&b?'('+a.code+' '+e.op+' '+b.code+')':null;
  }
  function contribution(s,scope,vector){
    if(!plain(s)||!plain(s.e))return null;
    if(sets(s,sum)&&s.e.k==='binary'&&s.e.op==='+'&&ref(s.e.a,sum)){
      if(vector)return literal(s.e.b)&&s.e.b.v===1n?term('1',1n):null;
      return value(s.e.b,scope);
    }
    if(s.k!=='if'||s.yes.length!==1||s.no.length>1||vector&&s.no.length)return null;
    const test=predicate(s.e,scope,vector),yes=contribution(s.yes[0],scope,vector);
    if(!test||!yes)return null;
    if(!s.no.length&&(yes.code==='1'||vector))
      return term(yes.code==='1'?test:'('+test+' & '+yes.code+')',1n);
    const no=s.no.length?contribution(s.no[0],scope,false):term('0',0n);
    return no&&term('('+test+' ? '+yes.code+' : '+no.code+')',yes.bound>no.bound?yes.bound:no.bound);
  }
  function window(at,vector=false){
    const scope=new Map();
    for(const [i,name] of inputs.entries()){
      if(at!==null&&at+i<width){
        const v=vars.get(history[at+i]);
        scope.set(name,term(String(v),v));
        continue;
      }
      const index=at===null?'wi - '+(width-i):String(at+i-width);
      let v=term(vector?'bytes'+i:'int32_t('+data+'['+index+'])',255n);
      if(flag&&i===0){
        const test=predicate(flag,new Map([[x,v]]),vector);
        if(!test)return null;
        // Vector comparisons produce all ones per true lane. The flag
        // stored by the source has the numeric value one instead.
        v=term(vector?'((Bytes)('+test+' & 1))':test,1n);
      }
      scope.set(name,v);
    }
    return contribution(action,scope,vector);
  }
  const body=window(null),prefix=history.map((_,i)=>window(i));
  if(!body||prefix.some(t=>!t))return false;
  const mask=action.k==='if'&&window(null,true);
  const bound=prefix.reduce((m,t)=>m>t.bound?m:t.bound,body.bound);
  // The standalone CLI has already limited the text length to INT32_MAX.
  if(!cli)emit('if ('+n+' < 0'+(bound>1n?' || '+n+' > INT64_MAX / '+bound:'')+') return false;');
  emit('int64_t foldResult = 0;');
  prefix.forEach((t,i)=>emit('if ('+n+' > '+i+') foldResult += '+t.code+';'));
  emit('int64_t wi = '+width+';');
  if(mask){
    // No unaligned dereferences or overreads. Each load starts at the
    // corresponding lag and ends at or before the last byte of the block.
    emit('#if defined(__AVX2__) && !defined(RAPTOR_NO_AVX2) && defined(__POPCNT__) && (defined(__GNUC__) || defined(__clang__))');
    function masks(size){
      const wide=size===64,word=wide?'uint64_t':'uint32_t',pop=wide?'__builtin_popcountll':'__builtin_popcount';
      const toMask=wide?'__builtin_ia32_cvtb2mask512':'__builtin_ia32_pmovmskb256';
      emit('if (wi <= '+n+' - '+size+') {');
      emit('    typedef uint8_t Bytes __attribute__((vector_size('+size+')));');
      emit('    typedef char Bits __attribute__((vector_size('+size+')));');
      emit('    auto matchBlock = [&](int64_t wi) {');
      for(const i of inputs.keys())if(mask.code.includes('bytes'+i)){
        emit('        Bytes bytes'+i+';');
        emit('        __builtin_memcpy(&bytes'+i+', '+data+' + (wi - '+(width-i)+'), '+size+');');
      }
      emit('        const auto matches = '+mask.code+';');
      emit('        return '+word+'('+toMask+'((Bits)matches));');
      emit('    };');
      if(!wide){
        // Four independent masks avoid serial population counts on AVX2.
        emit('    for (; wi <= '+n+' - 128; wi += 128) {');
        emit('        foldResult += __builtin_popcount(matchBlock(wi)) + __builtin_popcount(matchBlock(wi+32))');
        emit('                    + __builtin_popcount(matchBlock(wi+64)) + __builtin_popcount(matchBlock(wi+96));');
        emit('    }');
      }
      emit('    for (; wi <= '+n+' - '+size+'; wi += '+size+') foldResult += '+pop+'(matchBlock(wi));');
      emit('    if (wi < '+n+')');
      emit('        foldResult += '+pop+'(matchBlock('+n+' - '+size+') >> ('+size+' - ('+n+' - wi)));');
      emit('    wi = '+n+';');
      emit('}');
    }
    // A mask bit corresponds to one full predicate evaluation. Clang
    // can feed 64 comparisons directly into one integer population count.
    emit('#if defined(__AVX512BW__) && defined(__clang__) && !defined(RAPTOR_NO_AVX512)');
    masks(64);
    emit('else');
    emit('#endif');
    masks(32);
    emit('#endif');
  }
  // For a nonnegative sliding sum, the checked bounds in value() prove
  // that every operation fits a uint16_t lane. Widen bytes before the
  // first operation and flush partial sums before any lane can wrap.
  function lane(e){
    if(!plain(e))return null;
    if(literal(e))return String(e.v);
    if(e.k==='name'&&inputs.includes(e.name))return 'u'+inputs.indexOf(e.name);
    if(e.k!=='binary'||!['+','*','/'].includes(e.op))return null;
    const a=lane(e.a),b=lane(e.b);
    if(!a||!b||e.op==='/'&&(!literal(e.b)||e.b.v===0n))return null;
    return '('+a+' '+e.op+' '+b+')';
  }
  const packed=!flag&&width>0&&action.k==='set'&&body.bound>0n&&body.bound<=4095n&&lane(action.e.b);
  if(packed&&/u[0-9]/.test(packed)){
    const count=65535n/body.bound;
    emit('#if defined(__AVX2__) && !defined(RAPTOR_NO_AVX2) && (defined(__GNUC__) || defined(__clang__))');
    emit('typedef uint8_t Raw16 __attribute__((vector_size(16)));');
    emit('typedef uint16_t Wide16 __attribute__((vector_size(32)));');
    emit('auto windowBlock = [&](int64_t wi) {');
    for(const i of inputs.keys())if(packed.includes('u'+i)){
      emit('    Raw16 raw'+i+';');
      emit('    __builtin_memcpy(&raw'+i+', '+data+' + (wi - '+(width-i)+'), 16);');
      emit('    const Wide16 u'+i+' = __builtin_convertvector(raw'+i+', Wide16);');
    }
    emit('    return '+packed+';');
    emit('};');
    // Reserve one addition for a masked partial block, so even the last
    // subtotal is bounded by count * body.bound in every lane.
    emit('while ('+n+' - wi >= 16) {');
    emit('    Wide16 subtotal = {};');
    emit('    const int64_t blocks = ('+n+' - wi) / 16;');
    emit('    const int64_t end = wi + 16 * (blocks < '+count+' ? blocks : '+(count-1n)+');');
    emit('    for (; wi < end; wi += 16) subtotal += windowBlock(wi);');
    emit('    if (wi < '+n+' && '+n+' - wi < 16) {');
    emit('        const Wide16 offsets = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};');
    emit('        subtotal += windowBlock('+n+' - 16) & (offsets >= uint16_t(16 - ('+n+' - wi)));');
    emit('        wi = '+n+';');
    emit('    }');
    emit('    uint32_t total = 0;');
    emit('    for (unsigned j=0; j<16; ++j) total += subtotal[j];');
    emit('    foldResult += total;');
    emit('}');
    emit('#endif');
  }
  // Recognize the two arms of an absolute difference after peeling
  // the seed. An optional sentinel guard must hold for every byte.
  function difference(s){
    if(s?.k!=='if'||s.yes.length!==1||s.no.length!==1)return false;
    const t=s.e;
    if(t.k!=='binary'||!['>','>=','<','<='].includes(t.op))return false;
    const [hi,lo]=t.op.startsWith('>')?[t.a,t.b]:[t.b,t.a];
    if(!(ref(hi,x)&&ref(lo,history[0])||ref(lo,x)&&ref(hi,history[0])))return false;
    const sub=(arm,a,b)=>sets(arm,sum)&&arm.e.k==='binary'&&arm.e.op==='+'&&ref(arm.e.a,sum)&&
      arm.e.b.k==='binary'&&arm.e.b.op==='-'&&ref(arm.e.b.a,a.name)&&ref(arm.e.b.b,b.name);
    return sub(s.yes[0],hi,lo)&&sub(s.no[0],lo,hi);
  }
  const guarded=action.k==='if'&&!action.no.length&&action.e.k==='binary'&&action.e.op==='<'&&
    ref(action.e.a,history[0])&&literal(action.e.b)&&action.e.b.v>=256n;
  if(!flag&&width===1&&difference(guarded?action.yes[0]:action)){
    emit(`#if defined(__AVX2__) && !defined(RAPTOR_NO_AVX2) && (defined(__GNUC__) || defined(__clang__))
    if (${n} >= 33) {
        typedef char DiffBytes __attribute__((vector_size(32)));
        typedef uint8_t Index __attribute__((vector_size(32)));
        auto differences = [&](int64_t i, DiffBytes keep) {
            DiffBytes prev, curr;
            __builtin_memcpy(&prev, ${data}+(i-1), 32);
            __builtin_memcpy(&curr, ${data}+i, 32);
            return __builtin_ia32_psadbw256(prev & keep, curr & keep);
        };
        auto sums = differences(1, ~DiffBytes{});
        for (wi=33; wi<=${n}-32; wi+=32) sums += differences(wi, ~DiffBytes{});
        if (wi<${n}) {
            const Index offsets = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
                                   16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31};
            sums += differences(${n}-32, (DiffBytes)(offsets >= uint8_t(32-(${n}-wi))));
            wi = ${n};
        }
        for (int j=0; j<4; ++j) foldResult += sums[j];
    }
#endif`);
  }
  if(!width&&!flag&&action.k==='set'&&action.e.b.k==='binary'&&
     action.e.b.op==='*'&&ref(action.e.b.a,x)&&ref(action.e.b.b,x))
    require('./dot')(emit,data,n,'wi',false);
  if(body.bound<=1n){
    emit('for (; wi < '+n+'; ++wi) foldResult += '+body.code+';');
  }else{
    // 32768 * 65535 < INT32_MAX. Wider addition is only needed per chunk.
    emit('while (wi < '+n+') {');
    emit('    const int64_t stop = '+n+' - wi > 32768 ? wi + 32768 : '+n+';');
    emit('    int32_t part = 0;');
    emit('    for (; wi < stop; ++wi) part += '+body.code+';');
    emit('    foldResult += part;');
    emit('}');
  }
  return true;
};
