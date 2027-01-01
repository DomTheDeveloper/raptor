'use strict';
const engine=require('./engine'),fast=require('./fast'),tight=require('./tight');
const fs=require('node:fs'),crypto=require('node:crypto');

// Cover the first and last eight rows, then use a cache-line aligned
// interior. Overlap is safe because the inputs are stable and disjoint
// from the destination. All stores follow successful batch validation.
function storeBlocks(plan,gcc=false){
  if(!plan)return '';
  const triangle=plan.kind==='triangle';
  if(triangle&&!gcc)return '';
  const arithmetic=triangle?`Words y;
            __builtin_memcpy(&y,${plan.offset}+i,sizeof y);
            const auto sum = _mm512_cvtepu32_epi64(__builtin_bit_cast(__m256i,x+y));
            const auto next = _mm512_add_epi64(sum,_mm512_set1_epi64(1));
${plan.ifma?`#if defined(__AVX512IFMA__)
            const auto twice = _mm512_cvtepu32_epi64(__builtin_bit_cast(__m256i,y+y));
            const auto result = _mm512_srli_epi64(_mm512_madd52lo_epu64(twice,sum,next),1);
#else`:''}
            const auto offset = _mm512_cvtepu32_epi64(__builtin_bit_cast(__m256i,y));
            const auto result = _mm512_add_epi64(offset,_mm512_srli_epi64(_mm512_mul_epu32(sum,next),1));
${plan.ifma?'#endif':''}`:
    plan.kind==='round'?
    `const auto z = (x + ${plan.mask}u) & ~${plan.mask}u;`:
    gcc?`using Parts = ${plan.bits===8?'char':'short'} __attribute__((vector_size(32)));
            Words y;
            __builtin_memcpy(&y,b+i,sizeof y);
            const auto sums = __builtin_ia32_paddus${plan.bits===8?'b':'w'}256(
                __builtin_bit_cast(Parts,x), __builtin_bit_cast(Parts,y));
            const auto z = __builtin_bit_cast(Words,sums) & ${plan.mask}u;`:
    `using Parts = uint${plan.bits}_t __attribute__((vector_size(32)));
            Words y;
            __builtin_memcpy(&y,b+i,sizeof y);
            const auto sums = __builtin_elementwise_add_sat(
                __builtin_bit_cast(Parts,x), __builtin_bit_cast(Parts,y));
            const auto z = __builtin_bit_cast(Words,sums) & ${plan.mask}u;`;
  return `
        using Words = uint32_t __attribute__((vector_size(32)));
        ${gcc?'':'using Results = uint64_t __attribute__((vector_size(64)));'}
        const auto store = [&](size_t i) {
            Words x;
            __builtin_memcpy(&x,${plan.arg||'a'}+i,sizeof x);
            ${arithmetic}
            ${triangle?'_mm512_storeu_si512(out+i,result);':
            gcc?'_mm512_storeu_si512(out+i, _mm512_cvtepu32_epi64(__builtin_bit_cast(__m256i, z)));':
            'const Results values = __builtin_convertvector(z,Results); __builtin_memcpy(out+i,&values,sizeof values);'}
        };
        const size_t offset = (0u - (uintptr_t(out) >> 3)) & 7u;
        store(0);
        ${gcc?'#pragma GCC unroll 4':'#pragma clang loop unroll_count(4)'}
        for (size_t i=offset; i<=n-8; i+=8) store(i);
        store(n-8);
        return true;`;
}

const gccColumns='#if defined(__GNUC__) && !defined(__clang__) && __GNUC__ >= 12 && defined(__AVX2__) && defined(__AVX512F__) && !defined(RAPTOR_NARROW_COLUMNS)';
const wideColumns='#if defined(__AVX512F__) && defined(__clang__) && __clang_major__ >= 16 && !defined(RAPTOR_NARROW_COLUMNS)';

// When both inputs range from 0 through 2^k-1, the bitwise union has
// a bit at position k or above iff at least one input is out of range.
// For 32 bits every uint32_t already satisfies the contract.
function maskCheck(mask,blocks){
  const check=mask===0xffffffff?'':`uint32_t bits = 0;
    for (size_t i=0; i<n; ++i) bits |= a[i] | b[i];
    if (bits > ${mask}u) return false;`;
  if(!blocks)return check;
  return `${check}
${wideColumns}
    if (n && n % 32 == 0) {${storeBlocks(blocks)}
    }
#endif`;
}

// Keep two independent vectors of unsigned maxima through the whole
// prepass. Only the comparison mask needs to be reduced to a scalar.
// memcpy permits unaligned blocks without vector aliasing assumptions.
function peakCheck(loA,loB,limit,blocks){
  if(loA===0&&loB===0&&(limit&(limit+1))===0)return maskCheck(limit,blocks);
  return `${wideColumns}
    if (n && n % 32 == 0) {
        using Lanes = uint32_t __attribute__((vector_size(64)));
        Lanes peaks[2] = {};
        for (size_t i=0; i<n; i+=32) {
            for (size_t j=0; j<2; ++j) {
                Lanes x, y;
                __builtin_memcpy(&x, a+i+16*j, sizeof x);
                __builtin_memcpy(&y, b+i+16*j, sizeof y);
                const auto pair = __builtin_elementwise_max(x - ${loA}u, y - ${loB}u);
                peaks[j] = __builtin_elementwise_max(pair, peaks[j]);
            }
        }
        const auto peak = __builtin_elementwise_max(peaks[0], peaks[1]);
        if (__builtin_reduce_or(peak > ${limit}u)) return false;${storeBlocks(blocks)}
    } else
#endif
    {
        uint32_t peak = 0;
        for (size_t i=0; i<n; ++i)
            peak = std::max(peak, std::max(uint32_t(a[i]-${loA}u),uint32_t(b[i]-${loB}u)));
        if (peak > ${limit}u) return false;
    }`;
}

function compile(source,symbol,id){
  const original=fast.withContracts(engine.compile(source)),f=original[0];
  let plan=fast.columns(original,symbol);
  if(!plan&&original.length===1&&f.params.length===2&&
     f.params.every(p=>p.domain&&p.type==='int')&&!f.service&&!f.requires.length){
    // Only accept new internal bounds if both input domains are unchanged.
    const count=fns=>{
      const text=fast(fns);
      return text?text.split(/\) return false;|>> 32\) == 0|unsigned __int128/).length-1:null;
    };
    const other=fast.withContracts(tight.tight(source,original,count)?.functions);
    if(other&&other[0].params.every((p,i)=>p.name===f.params[i]?.name&&
       p.nonzero===f.params[i].nonzero&&p.domain?.[0]===f.params[i].domain[0]&&
       p.domain[1]===f.params[i].domain[1]))plan=fast.columns(other,symbol);
  }
  if(!plan)throw Error(symbol+': need a total two-input integer kernel with independent uint32 ranges. '+
    'State both limits for each parameter, for example "require 0 <= x <= 1_000_000".');
  const {body,intervals}=plan;
  const checks=intervals.map(([lo,hi],i)=>'('+('ab'[i])+'[i] - '+lo+'u > '+(hi-lo)+'u)');
  // Equal length domains need just one maximum. For x < lo the unsigned
  // offset wraps above hi-lo, even if hi is the largest uint32_t.
  const [[l0,h0],[l1,h1]]=intervals;
  const blocks=require('./instructionfold').blocks(f,intervals);
  const check=h0-l0===h1-l1?peakCheck(l0,l1,h0-l0,blocks):`unsigned bad = 0;
    for (size_t i=0; i<n; ++i) bad |= ${checks.join(' | ')};
    if (bad) return false;`;
  const declaration='bool '+symbol+'(const uint32_t* a, const uint32_t* b, int64_t* out, size_t n)';
  const definition=declaration.replace('* out','* __restrict out');
  const internal='column_detail::unit_'+id;
  const code=`#include <algorithm>
${blocks?gccColumns+'\n#include <immintrin.h>\n#endif':''}
namespace ${internal} {
${body}
}
extern "C" ${definition} {
    if (n && (!a || !b || !out)) return false;
    ${check}
    ${blocks?`
${gccColumns}
    if (n >= 8) {${storeBlocks(blocks,true)}
    }
#endif`:''}
    for (size_t i=0; i<n; ++i) {
        int64_t lane;
        if (!${internal}::raptor_lane_try(a[i], b[i], &lane)) return false;
        out[i] = lane;
    }
    return true;
}
`;
  const sha256=crypto.createHash('sha256').update(source).digest('hex');
  return {code,declaration,info:{symbol,intervals,sha256}};
}
// Use a separate prefix for wrappers, so a user kernel named foo_checked
// (or checked_foo) cannot collide with the checked wrapper for foo.
function diagnostics(entries){
  return `
#ifndef RAPTOR_COLUMN_DIAGNOSTICS_V1
#define RAPTOR_COLUMN_DIAGNOSTICS_V1
typedef enum {
    RAPTOR_COLUMN_OK = 0, RAPTOR_COLUMN_NULL = 1, RAPTOR_COLUMN_SIZE = 2,
    RAPTOR_COLUMN_OVERLAP = 3, RAPTOR_COLUMN_RANGE = 4, RAPTOR_COLUMN_INTERNAL = 5
} RaptorColumnCode;

typedef struct {
    RaptorColumnCode code;
    unsigned argument; // 1 = a, 2 = b, 3 = out, 0 = no single argument
    size_t row;        // zero-based, SIZE_MAX unless code is RANGE
    uint32_t value, lower, upper; // meaningful only for RANGE
} RaptorColumnResult;

// Flat address space. Non-null buffers must be live, correctly aligned,
// properly typed and have capacity for n elements. Keep inputs stable.
// These checks detect size overflow and output overlap, not object lifetimes.
static inline RaptorColumnResult RaptorColumnBuffers(
    const uint32_t *a, const uint32_t *b, int64_t *out, size_t n) {
    RaptorColumnResult r = {RAPTOR_COLUMN_OK, 0, SIZE_MAX, 0, 0, 0};
    if (!n) return r;
    if (!a || !b || !out) {
        r.code = RAPTOR_COLUMN_NULL;
        r.argument = !a ? 1 : !b ? 2 : 3;
        return r;
    }
    if (n > SIZE_MAX / sizeof(*out) || n > UINTPTR_MAX / sizeof(*out)) {
        r.code = RAPTOR_COLUMN_SIZE;
        return r;
    }
    const uintptr_t start[3] = {(uintptr_t)a, (uintptr_t)b, (uintptr_t)out};
    const uintptr_t inputBytes = n * sizeof(*a), outputBytes = n * sizeof(*out);
    for (unsigned j = 0; j < 3; ++j) {
        const uintptr_t bytes = j < 2 ? inputBytes : outputBytes;
        if (bytes - 1 > UINTPTR_MAX - start[j]) {
            r.code = RAPTOR_COLUMN_SIZE;
            r.argument = j + 1;
            return r;
        }
    }
    for (unsigned j = 0; j < 2; ++j) {
        const uintptr_t x = start[j], z = start[2];
        if (x <= z ? z-x < inputBytes : x-z < outputBytes) {
            r.code = RAPTOR_COLUMN_OVERLAP;
            r.argument = j + 1;
            return r;
        }
    }
    return r;
}

// Called only after rejection. Report the earliest bad row, a before b.
static inline RaptorColumnResult RaptorColumnFailure(
    const uint32_t *a, const uint32_t *b, size_t n,
    uint32_t aMin, uint32_t aMax, uint32_t bMin, uint32_t bMax) {
    for (size_t i = 0; i < n; ++i) {
        if (a[i] < aMin || a[i] > aMax) {
            RaptorColumnResult r = {RAPTOR_COLUMN_RANGE, 1, i, a[i], aMin, aMax};
            return r;
        }
        if (b[i] < bMin || b[i] > bMax) {
            RaptorColumnResult r = {RAPTOR_COLUMN_RANGE, 2, i, b[i], bMin, bMax};
            return r;
        }
    }
    RaptorColumnResult r = {RAPTOR_COLUMN_INTERNAL, 0, SIZE_MAX, 0, 0, 0};
    return r;
}
#endif

${entries.map(({info:{symbol,intervals}})=>`#if defined(__GNUC__) || defined(__clang__)
__attribute__((warn_unused_result))
#elif defined(__cplusplus) && __cplusplus >= 201703L
[[nodiscard]]
#endif
static inline RaptorColumnResult raptorcheck_${symbol.slice('raptor_'.length)}(
    const uint32_t *a, const uint32_t *b, int64_t *out, size_t n) {
    RaptorColumnResult r = RaptorColumnBuffers(a,b,out,n);
    if (r.code != RAPTOR_COLUMN_OK || !n || ${symbol}(a,b,out,n)) return r;
    return RaptorColumnFailure(a,b,n,${intervals.flat().map(value=>value+'u').join(',')});
}
`).join('\n')}`;
}

if(require.main===module){
  try{
    const entries=JSON.parse(fs.readFileSync(0,'utf8')).map(({source,symbol},i)=>compile(source,symbol,i));
    const header=`#pragma once
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#ifdef __cplusplus
extern "C" {
#endif
// Arrays hold n elements. Output must be disjoint from both inputs.
// A failed domain check leaves the entire destination untouched.
${entries.map(e=>e.declaration+';').join('\n')}
${diagnostics(entries)}
#ifdef __cplusplus
}
#endif
`;
    fs.writeFileSync('columns.h',header);
    // Preserve the target guard when consolidating headers. Non-x86
    // compilers can still build the scalar fallback for these kernels.
    const deps=Array.from(new Set(entries.flatMap(e=>e.code.split('\n').filter(l=>l.startsWith('#include ')))))
      .map(l=>l==='#include <immintrin.h>'?gccColumns+'\n'+l+'\n#endif':l);
    fs.writeFileSync('columns.cpp','#include "columns.h"\n'+deps.join('\n')+'\n'+
      entries.map(e=>e.code.replace(/^#include .*\n/gm,'')).join('\n'));
    console.log(JSON.stringify(entries.map(e=>e.info)));
  }catch(e){console.error(e.message||e);process.exitCode=1}
}
module.exports=compile;
