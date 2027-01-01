// Level 1 uses at most four probes and stops at eight matching bytes.
// Keep the original chain order, distance cutoff, and first longest match.
// Never examine bytes beyond the caller's available lookahead.
#include <stdint.h>
#if defined(RP_WIDE_MATCH) && defined(__AVX2__)
#include <immintrin.h>
#endif
static inline unsigned rp_match(deflate_state *s,IPos cur){
    const Bytef *scan=s->window+s->strstart;
    unsigned best=2,n=s->lookahead<MAX_MATCH?s->lookahead:MAX_MATCH;
    unsigned limit=s->strstart>MAX_DIST(s)?s->strstart-MAX_DIST(s):0;
    if(n>=8){
        uint64_t prefix;
        memcpy(&prefix,scan,8);
        // The hot path needs a single load per candidate. Avoid a second
        // byte comparison after a mismatching word. First 8-byte hit wins.
        for(int probe=0;probe<4;probe++){
            const Bytef *p=s->window+cur;
            uint64_t word;
            memcpy(&word,p,8);
            if(word==prefix){
                s->match_start=cur;
                unsigned k=8;
#if defined(RP_WIDE_MATCH) && defined(__AVX2__)
                // Only compare complete vectors inside the live lookahead.
                // A mismatch mask preserves the first differing byte.
                while(n-k>=32){
                    __m256i x=_mm256_loadu_si256((const __m256i_u*)(scan+k));
                    __m256i y=_mm256_loadu_si256((const __m256i_u*)(p+k));
                    unsigned diff=~(unsigned)_mm256_movemask_epi8(_mm256_cmpeq_epi8(x,y));
                    if(diff)return k+__builtin_ctz(diff);
                    k+=32;
                }
#endif
                while(n-k>=8){
                    uint64_t x,y;
                    memcpy(&x,scan+k,8);memcpy(&y,p+k,8);
                    if(x!=y)return k+__builtin_ctzll(x^y)/8;
                    k+=8;
                }
                while(k<n&&scan[k]==p[k])k++;
                return k;
            }
            unsigned k=__builtin_ctzll(word^prefix)/8;
            if(k>best){s->match_start=cur;best=k;}
            cur=s->prev[cur&s->w_mask];
            if(cur<=limit)break;
        }
        return best;
    }
    for(int probe=0;probe<4;probe++){
        const Bytef *p=s->window+cur;
        unsigned k=0;
        while(k<n&&scan[k]==p[k])k++;
        if(k>best){
            s->match_start=cur;
            best=k;
            if(best>=8||best==n)break;
        }
        cur=s->prev[cur&s->w_mask];
        if(cur<=limit)break;
    }
    return best;
}
