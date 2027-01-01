// A bounded unsigned-byte dot product and a first-index masked minimum.
#if defined(__AVX512VNNI__) && defined(__AVX512BW__)
#include <immintrin.h>
#endif
long rt_dot(const unsigned char *a,const unsigned char *b,long n) {
    long i=0,total=0;
#if defined(__AVX512VNNI__) && defined(__AVX512BW__)
    // Split unsigned multipliers at bit 7 to avoid signed byte overflow.
    __m512i sums=_mm512_setzero_si512(),high=sums;

    for(;i<n;i+=64) {
        __mmask64 k=n-i>=64?~0ull:(1ull<<(n-i))-1;
        __m512i x=_mm512_maskz_loadu_epi8(k,a+i), y=_mm512_maskz_loadu_epi8(k,b+i);
        sums=_mm512_dpbusd_epi32(sums,x,y);
        high=_mm512_dpbusd_epi32(high,x,_mm512_and_si512(_mm512_srli_epi16(y,7),_mm512_set1_epi8(1)));
        if ((i&32767)==32704) {
            total+=_mm512_reduce_add_epi32(sums)+256L*_mm512_reduce_add_epi32(high);
            high=sums=_mm512_setzero_si512();
        }
    }
    total+=_mm512_reduce_add_epi32(sums)+256L*_mm512_reduce_add_epi32(high);
#else
    for(;i<n;++i)total+=(long)a[i]*b[i];
#endif
    return total;
}
long rt_argmin(const long *v,const long *used,long n,long best){
    long i=0,idx=0;
#if defined(__AVX512VNNI__) && defined(__AVX512BW__)
    __m512i keys=_mm512_set1_epi64(best),indices=_mm512_setzero_si512();
    __m512i jj=_mm512_set_epi64(7,6,5,4,3,2,1,0);
    #pragma GCC unroll 4
    for(;i+8<=n;i+=8) {
        __m512i next=_mm512_loadu_si512(v+i);
        __mmask8 k=_mm512_cmpeq_epi64_mask(_mm512_loadu_si512(used+i),_mm512_setzero_si512());
        k=_mm512_mask_cmplt_epi64_mask(k,next,keys);
        keys=_mm512_mask_mov_epi64(keys,k,next);
        indices=_mm512_mask_mov_epi64(indices,k,jj);
        jj=_mm512_add_epi64(jj,_mm512_set1_epi64(8));
    }
    best=_mm512_reduce_min_epi64(keys);
    __mmask8 match=_mm512_cmpeq_epi64_mask(keys,_mm512_set1_epi64(best));
    idx=_mm512_mask_reduce_min_epi64(match,indices);
#endif
    for(;i<n;++i)if(!used[i] && v[i]<best){best=v[i];idx=i;}
    return idx;
}

// Evaluate independent unsigned-byte dot products against consecutive rows.
// Center the right operand to signed bytes, applying one shared correction.
// Four independent dependency chains let the CPU overlap the byte products.
// Transpose and reduce their partial sums together in 128-bit lanes.
#if defined(__AVX512VNNI__) && defined(__AVX512BW__)
static inline __attribute__((always_inline))
void rows_block(const unsigned char *a,const unsigned char *bt,long stride,long rows,long n,long *out,int chunks) {
    __m512i left[4],sum=_mm512_setzero_si512();
    const __m512i bias=_mm512_set1_epi8(-128);
    __mmask64 tail=n%64?(1ull<<(n%64))-1:~0ull;
    for(int t=0;t<chunks;t++){
        left[t]=_mm512_maskz_loadu_epi8(t+1==chunks?tail:~0ull,a+64*t);
        sum=_mm512_add_epi64(sum,_mm512_sad_epu8(left[t],_mm512_setzero_si512()));
    }
    __m128i adjust=_mm_set1_epi32((int)_mm512_reduce_add_epi64(sum)*128);
    for(long j=0;j+4<=rows;j+=4,bt+=stride*4){
        __m512i u=_mm512_setzero_si512(),v=u,w=u,x=u;
        for(int t=0;t<chunks;t++){
            const unsigned char *b=bt+64*t;
            __mmask64 m=t+1==chunks?tail:~0ull;
            u=_mm512_dpbusd_epi32(u,left[t],_mm512_xor_si512(_mm512_maskz_loadu_epi8(m,b),bias));
            v=_mm512_dpbusd_epi32(v,left[t],_mm512_xor_si512(_mm512_maskz_loadu_epi8(m,b+stride),bias));
            w=_mm512_dpbusd_epi32(w,left[t],_mm512_xor_si512(_mm512_maskz_loadu_epi8(m,b+2*stride),bias));
            x=_mm512_dpbusd_epi32(x,left[t],_mm512_xor_si512(_mm512_maskz_loadu_epi8(m,b+3*stride),bias));
        }
        __m512i uv=_mm512_add_epi32(_mm512_unpacklo_epi32(u,v),_mm512_unpackhi_epi32(u,v));
        __m512i wx=_mm512_add_epi32(_mm512_unpacklo_epi32(w,x),_mm512_unpackhi_epi32(w,x));
        __m512i all=_mm512_add_epi32(_mm512_unpacklo_epi64(uv,wx),_mm512_unpackhi_epi64(uv,wx));
        __m256i half=_mm256_add_epi32(_mm512_castsi512_si256(all),_mm512_extracti64x4_epi64(all,1));
        __m128i dots=_mm_add_epi32(_mm256_castsi256_si128(half),_mm256_extracti128_si256(half,1));
        _mm256_storeu_si256((__m256i*)(out+j),_mm256_cvtepi32_epi64(_mm_add_epi32(dots,adjust)));
    }
}
#endif

void rt_dot_rows(const unsigned char *a,const unsigned char *bt,long stride,long rows,long n,long *out) {
    long j=0;
#if defined(__AVX512VNNI__) && defined(__AVX512BW__)
    if (rows>=4 && n>0 && n<=256) {
        switch ((n+63)/64) {
            case 1: rows_block(a,bt,stride,rows,n,out,1); break;
            case 2: rows_block(a,bt,stride,rows,n,out,2); break;
            case 3: rows_block(a,bt,stride,rows,n,out,3); break;
            case 4: rows_block(a,bt,stride,rows,n,out,4); break;
        }
        j=rows&~3L;
    }
#endif
    for(;j<rows;++j)out[j]=rt_dot(a,bt+j*stride,n);
}
