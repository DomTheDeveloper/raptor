/* Eight independent fixed-point quadratic recurrences. The source backend
 * uses -fwrapv. Products and sums below implement the same low 64 bits
 * even for an intermediate outside the signed range. Each quotient is a
 * signed division by a positive power of two, truncating toward zero. */
#if defined(__AVX512DQ__) && defined(__AVX512F__)
#include <immintrin.h>
static inline __m512i divide_scaled(__m512i x,__m512i bias,__m128i shift) {
    __m512i sign=_mm512_srai_epi64(x,63);
    return _mm512_sra_epi64(_mm512_add_epi64(x,_mm512_and_si512(sign,bias)),shift);
}
#endif

long rt_orbit(const long *x, const long *y, long steps, unsigned shift, long threshold) {
    unsigned long d=1UL<<shift;
#if defined(__AVX512DQ__) && defined(__AVX512F__)
    __m128i count=_mm_cvtsi32_si128((int)shift);
    __m512i a=_mm512_setzero_si512(), b=a, aa=a, bb=a;
    __m512i bias=_mm512_set1_epi64((long)(d-1));
    __m512i cr=_mm512_loadu_si512(x), ci=_mm512_loadu_si512(y);
    __m512i bound=_mm512_set1_epi64(threshold);
    __mmask8 live=255;
    for (long i=0; i<steps; ++i) {
        __m512i diff=_mm512_sub_epi64(aa,bb);
        __m512i twice=_mm512_mullo_epi64(_mm512_add_epi64(a,a),b);
        a=_mm512_add_epi64(divide_scaled(diff,bias,count),cr);
        b=_mm512_add_epi64(divide_scaled(twice,bias,count),ci);
        aa=_mm512_mullo_epi64(a,a);
        bb=_mm512_mullo_epi64(b,b);
        /* Dead lanes are masked permanently. They have no effects and
         * continuing modular arithmetic in them cannot fault. */
        live=_mm512_mask_cmple_epi64_mask(live,_mm512_add_epi64(aa,bb),bound);
        if (!live) return 0;
    }
    unsigned r=live;
    r=((r&0x55)<<1)|((r>>1)&0x55);
    r=((r&0x33)<<2)|((r>>2)&0x33);
    return (long)(((r&15)<<4)|(r>>4));
#else
    long bits=0;
    for (int lane=0; lane<8; ++lane) {
        unsigned long a=0,b=0,aa=0,bb=0;
        long alive=1;
        for (long i=0; i<steps; ++i) {
            unsigned long next=(unsigned long)((long)(aa-bb)/(long)d)+(unsigned long)x[lane];
            b=(unsigned long)((long)(2*a*b)/(long)d)+(unsigned long)y[lane];
            a=next;aa=a*a;bb=b*b;
            if ((long)(aa+bb)>threshold) {alive=0;break;}
        }
        bits=bits*2+alive;
    }
    return bits;
#endif
}
