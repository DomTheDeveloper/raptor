#!/usr/bin/env node
'use strict';
// Optional backend for strict byte reductions. Assertions introduced by
// "# ensure" are mandatory here and checked against the compiler's typed AST.
const fs=require('node:fs'), R=require('../../certified/src/engine.js');
const assume=(ok,msg='This source is outside the checked byte reduction profile.')=>{
 if(!ok)throw Object.assign(new Error(msg),{code:'ReductionError'});
};
const id=(x,n)=>x?.k==='name'&&x.name===n;
const val=(x,n)=>x?.k==='num'&&x.v===n;
function lower(src, symbol){
 assume(/^raptor_[a-z][a-z0-9_]*$/.test(symbol));
 const info=R.certify(src);
 if(!info.ok)throw Object.assign(new Error(info.message),info);
 const fs=R.compile(src,{optimize:false});
 assume(fs.length===1);
 const [f]=fs;
 assume(f.type==='int'&&f.declaration==='int'&&f.params.length===1&&f.params[0].type==='text'&&!f.nonzero&&!f.domain&&
   !f.resources&&f.mode==='finite'&&f.body.length===3&&!f.maybe&&!f.unit);
 const [init,loop,ret]=f.body, p=f.params[0].name;
 assume(init.declaration==='int'&&init.k==='var'&&val(init.e,0n)&&!init.nonzero&&!init.domain);
 assume(loop.k==='for'&&loop.from===p&&loop.body.length===1);
 assume(ret.k==='return'&&id(ret.e,init.name));
 const [first]=loop.body, x=loop.name;
 let count=first.k==='if', classifier=null, step=first;
 if(count){
   assume(first.no.length===0&&first.yes.length===1);
   classifier=require('./classify')(first.e,x);
   step=first.yes[0];
 }
 assume(step.k==='set'&&step.name===init.name&&step.e.k==='binary'&&
   step.e.op==='+'&&id(step.e.a,init.name));
 assume(count?val(step.e.b,1n):id(step.e.b,x));
 const spec=count?'count('+p+', '+classifier.text+')':'sum('+p+')';
 assume(src.split(/\r?\n/)[0]==='# ensure result == '+spec&&(src.match(/#\s*ensure/g)||[]).length===1,
   'Declare exactly one matching reduction on line 1 with # ensure result == '+spec);
 // Zeroing a masked final load alone is insufficient for predicates matching
 // zero. The valid-lane mask applies to the comparison result too.
 const threshold=count?classifier.init:'';
 const scalar=count?classifier.scalar:'p[i]';
 const lane=(offset,index=0,tail=false)=>{
    const v=tail?'_mm512_maskz_loadu_epi8(valid,p+i)':'_mm512_loadu_si512(p+i+'+offset+')';
    if(!count)return 's'+index+'=_mm512_add_epi64(s'+index+',_mm512_sad_epu8('+v+',zero));';
    const predicate=classifier.mask(v);
    return 's'+index+'+=(uint64_t)__builtin_popcountll('+(tail?'valid & ':'')+predicate+');';
 };
 const initv=count?'uint64_t s0=0,s1=0,s2=0,s3=0;':
     'const __m512i zero=_mm512_setzero_si512(); __m512i s0=zero,s1=zero,s2=zero,s3=zero;';
 const final=count?'s0+s1+s2+s3':'(uint64_t)_mm512_reduce_add_epi64(_mm512_add_epi64(_mm512_add_epi64(s0,s1),_mm512_add_epi64(s2,s3)))';
 const unroll=8;
 const body=Array.from({length:unroll},(_,i)=>lane(64*i,i%4)).join('\n        ');
 const code=`#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#if (defined(__AVX512BW__) || (defined(RAPTOR_AVX2) && defined(__AVX2__) && defined(__x86_64__))) && defined(__POPCNT__)
#include <immintrin.h>
#endif
bool ${symbol}(const uint8_t *p,size_t n,uint64_t *out){
    if(!p || !out || n>UINT32_MAX) return false;
    size_t i=0;
#if defined(__AVX512BW__) && defined(__POPCNT__)
    ${threshold}
    ${initv}
    for(; n-i>=${64*unroll}; i+=${64*unroll}){
        ${body}
    }
    for(; n-i>=64; i+=64){
        ${lane(0)}
    }
    if(i<n){
        const __mmask64 valid=(UINT64_C(1)<<(n-i))-1;
        ${lane(0,0,true)}
    }
    uint64_t sum=${final};
${require('./avx2')(classifier)}
#else
    uint64_t sum=0;
    for(;i<n;++i) sum+=${scalar};
#endif
    *out=sum;
    return true;
}
`;
 const limit=4294967295,maximum=limit*(count?1:255);
 assume(Number.isSafeInteger(maximum)&&BigInt(maximum)<(1n<<63n));
 return {code,truth:classifier?.truth,params:classifier?.params,report:{function:f.name,symbol,spec,admittedBytes:[0,limit],result:[0,maximum],
   classifier:classifier?.kind||'sum',allocationBytes:0,vectorBlock:64,unroll,tail:'load and predicate masked to remaining lanes',
   contract:'A readable byte slice and a distinct writable u64. Neither pointer may be null.',
   evidence:info.proofs}};
}
module.exports=lower;
if(require.main===module){
 const [file,name,report]=process.argv.slice(2);
 try{
  const result=lower(fs.readFileSync(file,'utf8'),name);
  if(report)fs.writeFileSync(report,JSON.stringify(result.report,null,2)+'\n');
  process.stdout.write(result.code);
 }catch(e){
  console.error((e.code||'ReductionError')+' '+e.message);
  process.exitCode=1;
 }
}
