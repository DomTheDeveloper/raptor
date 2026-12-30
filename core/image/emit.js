'use strict';
// Target scheduling only. Parsing, source legality and reciprocal synthesis
// are shared with the archived frontend. Invalid source cannot reach lowering.
const fs=require('node:fs');
const archived=require('../../images/image.js');
function plan(c) {
  const w=c.input[1], ow=c.output[1], [kh,kw]=c.window;
  const {kind,lanes,div}=c.schedule;
  if(w%32 || kh<2 || c.columnBytes!==2 || ow<64) return null;
  if(kind==='prefix' && lanes===16 && c.bounds.columnMax<=32767 &&
     div.kind==='ceiling-f32' && kw<=256 && ((ow-1)%16)<4)
    return {kind:'head-scan',lanes,head:1+(ow-1)%16};
  if(kind==='tree' && lanes===32 && kw===7 && w<=512 && div.kind==='ceiling')
    return {kind:'strip7',lanes,blocks:w/32,tail:26};
  return null;
}
function lower(c,plan) {
  const [h,w]=c.input, [oh,ow]=c.output, [kh,kw]=c.window;
  const {kind,head}=plan, {div}=c.schedule;
  const lines=[];
  const add=(...l)=>lines.push(...l);
  add('#include <stddef.h>','#include <stdint.h>','#include <immintrin.h>',
    'int '+c.export+'(const uint8_t *src, size_t n, uint8_t *dst, size_t m) {',
    '    enum { W='+w+', H='+h+', K='+kw+', R='+kh+', OW='+ow+', OH='+oh+', B='+c.offset+', D='+c.divisor+' };',
    '    if (!src || !dst || n != W*H || m != OW*OH) return 0;',
    '    const uintptr_t a=(uintptr_t)src, b=(uintptr_t)dst;',
    '    if (b>=a ? b-a<n : a-b<m) return 0;');
  if(kind==='strip7'){
    const n=w/32, scale=div.multiplier*2**Math.max(0,16-div.shift);
    for(let j=0;j<n;j++)add('    __m512i v'+j+'=_mm512_setzero_si512();');
    add('    for (size_t y=0; y<H; ++y) {');
    for(let j=0;j<n;j++)add('        v'+j+'=_mm512_add_epi16(v'+j+',_mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i*)(src+y*W+'+(j*32)+'))));');
    add('        if (y<R-1) continue;', '        if (y>=R) {');
    for(let j=0;j<n;j++)add('            v'+j+'=_mm512_sub_epi16(v'+j+',_mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i*)(src+(y-R)*W+'+(j*32)+'))));');
    add('        }','        uint8_t *row=dst+(y-R+1)*OW;');
    // t[x] = col[x]+col[x+2]+col[x+4]. Last 6 output lanes are masked.
    const shift=(j,d)=>'_mm512_alignr_epi32(v'+Math.min(n-1,j+1)+',v'+j+','+(d/2)+')';
    for(let j=0;j<n;j++)
      add('        __m512i t'+j+'=_mm512_add_epi16(v'+j+',_mm512_add_epi16('+shift(j,2)+','+shift(j,4)+'));');
    const p=Array.from({length:32},(_,i)=>32-i).join(',');
    add('        __m512i one=_mm512_set_epi16('+p+');');
    for(let j=0;j<n;j++){
      add('        {',
          '            __m512i odd=_mm512_permutex2var_epi16(t'+j+',one,t'+Math.min(n-1,j+1)+');',
          '            __m512i n0=_mm512_add_epi16(_mm512_set1_epi16(B),_mm512_add_epi16('+shift(j,6)+',_mm512_add_epi16(t'+j+',odd)));',
          '            __m512i q=_mm512_mulhi_epu16(n0,_mm512_set1_epi16('+(scale>32767?scale-65536:scale)+'));',
          '            q=_mm512_srli_epi16(q,'+Math.max(0,div.shift-16)+');',
          j+1===n?'            _mm512_mask_cvtepi16_storeu_epi8(row+'+(32*j)+',0x03ffffffu,q);':
          '            _mm256_storeu_si256((__m256i*)(row+'+(32*j)+'),_mm512_cvtepi16_epi8(q));',
          '        }');
    }
    add('    }','    return 1;','}');
    return lines.join('\n');
  }
  add('    _Alignas(64) uint16_t col[W];',
    '    for (size_t j=0; j<W; ++j) col[j]=src[j];',
    '    for (size_t r=1; r<R; ++r)',
    '        for (size_t j=0; j<W; ++j) col[j]+=src[r*W+j];',
    '    for (size_t y=0; y<OH; ++y) {',
    '        if (y) {',
    '            const uint8_t *lo=src+(y-1)*W, *hi=lo+R*W;',
    '            for (size_t j=0; j<W; j+=32) {',
    '                __m512i a0=_mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i*)(lo+j)));',
    '                __m512i a1=_mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i*)(hi+j)));',
    '                __m512i v=_mm512_add_epi16(_mm512_load_si512(col+j),_mm512_sub_epi16(a1,a0));',
    '                _mm512_store_si512(col+j,v);',
    '            }',
    '        }',
    '        uint8_t *row=dst+y*OW;',
    '        __m512i root=_mm512_setzero_si512();');
  for(let i=0;i<kw;i+=32){
    const v=i+32<=kw?'_mm512_load_si512(col+'+i+')':
      '_mm512_maskz_loadu_epi16(0x'+(2**(kw-i)-1).toString(16)+'u,col+'+i+')';
    add('        root=_mm512_add_epi32(root,_mm512_madd_epi16('+v+',_mm512_set1_epi16(1)));');
  }
  add('        uint32_t sum=(uint32_t)_mm512_reduce_add_epi32(root)+B;');
  for(let i=0;i<head;i++){
    if(i) add('        sum+=col[K+'+(i-1)+']-col['+(i-1)+'];');
    add('        row['+i+']=(uint8_t)(sum/D);');
  }
  add('        __m512i carry=_mm512_set1_epi32((int)sum);',
    '        for (size_t x='+head+'; x<OW; x+=16) {',
    '            __m256i lo=_mm256_loadu_si256((const __m256i*)(col+x-1));',
    '            __m256i hi=_mm256_loadu_si256((const __m256i*)(col+x+K-1));',
    '            __m512i d=_mm512_cvtepi16_epi32(_mm256_sub_epi16(hi,lo));');
  for(const shift of [1,2,4,8])
    add('            d=_mm512_add_epi32(d,_mm512_alignr_epi32(d,_mm512_setzero_si512(),'+(16-shift)+'));');
  add('            __m512i n0=_mm512_add_epi32(carry,d);',
    '            carry=_mm512_add_epi32(carry,_mm512_permutexvar_epi32(_mm512_set1_epi32(15),d));',
    '            __m512 scale=_mm512_set1_ps(0x'+div.multiplier.toString(16)+'p-'+div.shift+'f);',
    '            __m512 p=_mm512_mul_round_ps(_mm512_cvtepi32_ps(n0),scale,_MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC);',
    '            __m512i q=_mm512_cvtt_roundps_epi32(p,_MM_FROUND_NO_EXC);',
    '            _mm_storeu_si128((__m128i*)(row+x),_mm512_cvtepi32_epi8(q));',
    '        }','    }','    return 1;','}');
  return lines.join('\n');
}
function compile(source,options={}) {
  const result=archived.compile(source,options);
  if(!result.ok)return result;
  const c=result.certificate, schedule=plan(c);
  if(!schedule)return result;
  const code=['#if defined(__AVX512F__) && defined(__AVX512BW__)',lower(c,schedule),
    '#else',result.code,'#endif',''].join('\n');
  c.schedule={...c.schedule,...schedule};
  return {ok:true,certificate:c,code};
}
module.exports=Object.freeze({compile});
if(require.main===module){
  try{
    if(process.argv.length!==4) throw Error('Usage: node core/image/emit.js SOURCE raptor_NAME');
    const r=compile(fs.readFileSync(process.argv[2],'utf8'),{name:process.argv[3]});
    if(!r.ok) throw Error(r.code+' at '+r.line+' '+r.message);
    process.stdout.write(r.code);
  }catch(e){console.error(e.message);process.exitCode=1}
}
