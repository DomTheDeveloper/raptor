/* A chain of masked prefix reversals on an initially zero-padded array.
   The return is the first stopping index, or limit if the final head is
   exactly zero, or -1 if there was no stop and the final head is nonzero.
   Caller proves 0 <= length <= mask+1 <= 8, mask+1 a power of two and
   0 <= limit. No assumption that the input is a permutation. */
#if defined(__AVX512F__) && defined(__SSSE3__) && defined(__SSE4_1__)
#include <immintrin.h>
#endif
long rt_reverse(const long *array,long length,long mask,long limit) {
#if defined(__AVX512F__) && defined(__SSSE3__) && defined(__SSE4_1__)
    const __m512i v=_mm512_maskz_loadu_epi64((__mmask8)((1u<<length)-1u),array);
    const __mmask8 nonzero=_mm512_cmpneq_epi64_mask(v,_mm512_setzero_si512());
    /* Encode true zero as zero. All other values map to 1..mask+1
       with their original low bits. This distinguishes exact zero
       from a nonzero multiple of mask+1 in the final test. */
    const __m512i one=_mm512_set1_epi64(1);
    __m512i residues=_mm512_and_si512(_mm512_sub_epi64(v,one),_mm512_set1_epi64(mask));
    __m128i row=_mm512_cvtepi64_epi8(_mm512_maskz_add_epi64(nonzero,residues,one));
    const __m128i base=_mm_setr_epi8(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15);
    for(long i=0;i<limit;++i) {
        if(!(_mm_cvtsi128_si32(row)&(int)mask)) return i;
        /* A nonterminal first byte equals k, without any tag. Lanes
           0..k take k-j. For all others the subtraction has its sign
           bit set, so blend chooses j and leaves the suffix unchanged. */
        __m128i head=_mm_shuffle_epi8(row,_mm_setzero_si128());
        __m128i diff=_mm_sub_epi8(head,base);
        row=_mm_shuffle_epi8(row,_mm_blendv_epi8(diff,base,diff));
    }
    return (_mm_cvtsi128_si32(row)&255)?-1:limit;
#else
    long row[8]={0};
    for (long i=0; i<length; ++i) row[i]=array[i];
    for (long i=0;i<limit;++i) {
        long k=row[0]&mask;
        if(!k) return i;
        for (long j=0; j<(k+1)/2; ++j) {
            long a=row[j];row[j]=row[k-j];row[k-j]=a;
        }
    }
    return row[0]==0?limit:-1;
#endif
}
