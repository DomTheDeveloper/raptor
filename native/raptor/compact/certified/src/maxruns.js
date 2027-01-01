'use strict';
// A counter that resets to zero measures consecutive true predicates.
// With a one-byte history and a reset to one, count true adjacent pairs
// instead. Either arm on the first byte gives one, regardless of the seed.
module.exports=function maxruns(fn,env,emit,lit,cli=false){
  const plain=t=>t&&!t.flow&&!t.num&&!t.wraps&&!t.within&&!t.fit&&!t.check&&!t.act;
  const is=(t,k)=>plain(t)&&t.k===k;
  const ref=(t,name)=>is(t,'name')&&t.name===name;
  const num=(t,n)=>is(t,'num')&&t.v===n;
  if(!plain(fn)||fn.service||fn.fields||fn.maybe||fn.externalIO||fn.type!=='int'||
     fn.params.length!==1||fn.params[0].type!=='text'||!plain(fn.params[0])||
     fn.body.length<4||fn.body.length>5)return false;
  const loop=fn.body.at(-2),ret=fn.body.at(-1),vars=fn.body.slice(0,-2);
  if(!is(loop,'for')||loop.from!==fn.params[0].name||!is(ret,'return')||!is(ret.e,'name')||
     !vars.every(d=>is(d,'var')&&d.type==='int'&&!d.nonzero&&is(d.e,'num')&&
       d.floor==null&&d.ceiling==null&&(d.declaration==='int'||d.domain)))return false;
  const input=env.get(loop.from),x=loop.name,best=ret.e.name;
  const decls=new Map(vars.map(d=>[d.name,d]));
  if(!input?.size||input.type!=='uint8_t'||!decls.has(best)||
     new Set([loop.from,x,...decls.keys()]).size!==vars.length+2)return false;

  const pairs=vars.length===3,branch=loop.body[0],shift=loop.body[2];
  if(!is(branch,'if')||!is(branch.e,'binary'))return false;
  let previous;
  if(pairs){
    if(loop.body.length!==3||shift?.k!=='set'||!plain({...shift,fit:null})||
       !ref(shift.e,x)||shift.name===best)return false;
    previous=shift.name;
    const d=decls.get(previous);
    if(!d||d.e.v<0n||d.e.v>65535n)return false;
    // A checked history store is redundant only when it admits the seed
    // and every byte, and all attached checks are for that very range.
    if(d.domain&&(d.domain[0]>0n||d.domain[1]<255n||d.domain[1]<d.e.v))return false;
    if(shift.fit&&(!d.domain||!Array.isArray(shift.fit)||!shift.fit.every(t=>!t.check&&
       (t.k==='under'&&t.limit===d.domain[0]||t.k==='over'&&t.limit===d.domain[1]))))return false;
  }else if(loop.body.length!==1&&loop.body.length!==2)return false;
  const counters=vars.filter(d=>d.name!==previous);
  if(!counters.every(d=>!d.domain&&num(d.e,0n)))return false;
  const count=counters.find(d=>d.name!==best).name;

  // Require the entire update, including the position of the maximum test.
  const sets=(s,name)=>is(s,'set')&&s.name===name;
  const reset=a=>a.length===1&&sets(a[0],count)&&num(a[0].e,pairs?1n:0n);
  const inverted=reset(branch.yes),grow=inverted?branch.no:branch.yes;
  if(!inverted&&!reset(branch.no))return false;
  const inside=loop.body.length===1,inc=grow[0],save=inside?grow[1]:loop.body[1];
  if(grow.length!==(inside?2:1)||!sets(inc,count)||!is(inc.e,'binary')||
     inc.e.op!=='+'||!ref(inc.e.a,count)||!num(inc.e.b,1n)||
     !is(save,'if')||save.no.length||save.yes.length!==1||!sets(save.yes[0],best)||
     !ref(save.yes[0].e,count)||!is(save.e,'binary')||
     !(save.e.op==='>'&&ref(save.e.a,count)&&ref(save.e.b,best)||
       save.e.op==='<'&&ref(save.e.a,best)&&ref(save.e.b,count)))return false;

  const test=branch.e,flip=ref(test.b,x),rhs=flip?test.a:test.b;
  if(!ref(flip?test.b:test.a,x)||!['==','!=','>','<','>=','<='].includes(test.op))return false;
  if(pairs?!ref(rhs,previous):!is(rhs,'num')||rhs.v<0n||rhs.v>255n)return false;
  const compare=(a,b)=>flip?b+' '+test.op+' '+a:a+' '+test.op+' '+b;
  const data=input.id,n=input.size.id;
  const vector=compare('runBytes',pairs?'runPrev':String(rhs.v));
  const scalar=compare(data+'[ri]',pairs?data+'[ri-1]':lit(rhs.v));

  // Each length, including a run crossing block boundaries, is at most n.
  if(!cli)emit('if ('+n+' < 0) return false;');
  emit('int64_t foldResult = 0, runTail = 0, ri = '+(pairs?1:0)+';');
  emit('#if defined(__AVX2__) && !defined(RAPTOR_NO_AVX2) && (defined(__GNUC__) || defined(__clang__))');
  emit('typedef uint8_t RunBytes __attribute__((vector_size(32)));');
  emit('typedef char RunBits __attribute__((vector_size(32)));');
  emit('auto runMask = [&](int64_t ri) {');
  emit('    RunBytes runBytes;');
  emit('    __builtin_memcpy(&runBytes, '+data+' + ri, 32);');
  if(pairs){
    emit('    RunBytes runPrev;');
    emit('    __builtin_memcpy(&runPrev, '+data+' + (ri - 1), 32);');
  }
  emit('    return '+(inverted?'~':'')+'uint32_t(__builtin_ia32_pmovmskb256((RunBits)('+vector+')));');
  emit('};');
  if(!pairs&&(test.op==='=='&&inverted||test.op==='!='&&!inverted)){
    // For a single excluded byte, visit delimiter positions rather than
    // shortening runs one byte at a time. Keep the final open run separate.
    emit(`if (${n} >= 32) {
        int64_t start=0;
        auto consume = [&](int64_t pos, uint64_t gaps) {
            if (!gaps) return;
            const int64_t first = pos + __builtin_ctzll(gaps);
            const int64_t last = pos + (63 - __builtin_clzll(gaps));
            if (first - start > foldResult) foldResult = first - start;
            // An interior run must fit strictly between the extreme gaps.
            if (last - first - 1 > foldResult && gaps != UINT64_MAX) {
                int64_t previous = first;
                for (gaps &= gaps-1; gaps; gaps &= gaps-1) {
                    const int64_t at = pos + __builtin_ctzll(gaps);
                    if (at - previous - 1 > foldResult) foldResult = at - previous - 1;
                    previous = at;
                }
            }
            start = last+1;
        };
        auto delimiters = [&](int64_t pos) {
#if defined(__AVX512BW__) && defined(__clang__) && !defined(RAPTOR_NO_AVX512)
            typedef uint8_t Wide __attribute__((vector_size(64)));
            typedef char WideMask __attribute__((vector_size(64)));
            Wide v;
            __builtin_memcpy(&v,${data}+pos,64);
            return uint64_t(__builtin_ia32_cvtb2mask512((WideMask)(v==${rhs.v})));
#else
            return ~runMask(pos) | (uint64_t(~runMask(pos+32)) << 32);
#endif
        };
        for (; ri <= ${n} - 64 && foldResult < 62; ri += 64)
            consume(ri, delimiters(ri));
        // Once the record covers every possible interior run, the first
        // and last delimiter alone suffice, regardless of their distance.
        for (; ri <= ${n} - 64; ri += 64) {
            const uint64_t gaps = delimiters(ri);
            if (!gaps) continue;
            const int64_t length = ri - start + __builtin_ctzll(gaps);
            if (length > foldResult) foldResult = length;
            start = ri + 64 - __builtin_clzll(gaps);
        }
        if (ri < ${n}) {
            const int left = int(${n} - ri);
            const uint64_t end = ~runMask(${n} - 32);
            consume(ri, left <= 32 ? end >> (32-left)
                                   : ~runMask(ri) | (end << (left-32)));
        }
        ri = ${n};
        runTail = ri - start;
    }`);
  }else{
    emit('for (; ri <= '+n+' - 32; ri += 32) {');
    emit('    uint32_t mask = runMask(ri);');
    // Bit zero is the first byte. A full block extends the carry without
    // finishing it. Otherwise the first and last zero delimit the two ends.
    emit('    if (mask == UINT32_MAX) { runTail += 32; continue; }');
    emit('    runTail += __builtin_ctz(~mask);');
    emit('    if (runTail > foldResult) foldResult = runTail;');
    emit('    runTail = __builtin_clz(~mask);');
    // A longer run within this block requires two hits exactly foldResult
    // positions apart. Only then count by stripping one bit from every run
    // at once. Short-circuit before any shift by 32 or more.
    emit('    if (foldResult < 31 && (mask & (mask >> foldResult))) {');
    emit('        int length = 0;');
    emit('        do { ++length; mask &= mask >> 1; } while (mask);');
    emit('        if (length > foldResult) foldResult = length;');
    emit('    }');
    emit('}');
    // A right shift leaves a zero sentinel after the last real bit.
    // No more bytes follow, so there is no outgoing carry to compute.
    emit(`if (${n} >= ${pairs?33:32} && ri < ${n}) {
        uint32_t bits = runMask(${n} - 32) >> (32 - (${n} - ri));
        runTail += __builtin_ctz(~bits);
        if (runTail > foldResult) foldResult = runTail;
        if (foldResult < 31 && (bits & (bits >> foldResult))) {
            int length = 0;
            do { ++length; bits &= bits >> 1; } while (bits);
            if (length > foldResult) foldResult = length;
        }
        ri = ${n};
    }`);
  }
  emit('#endif');
  emit('for (; ri < '+n+'; ++ri) {');
  emit('    if ('+(inverted?'!':'')+'('+scalar+')) ++runTail;');
  emit('    else { if (runTail > foldResult) foldResult = runTail; runTail = 0; }');
  emit('}');
  emit('if (runTail > foldResult) foldResult = runTail;');
  if(pairs)emit('if ('+n+' > 0) ++foldResult;');
  return true;
};
