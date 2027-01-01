// Level 1 uses at most four probes and stops at eight matching bytes.
// Keep the original chain order, distance cutoff, and first longest match.
// Never examine bytes beyond the caller's available lookahead.
#include <stdint.h>
static inline unsigned rp_match(deflate_state *s,IPos cur){
    const Bytef *scan=s->window+s->strstart;
    unsigned best=2,n=s->lookahead<MAX_MATCH?s->lookahead:MAX_MATCH;
    unsigned limit=s->strstart>MAX_DIST(s)?s->strstart-MAX_DIST(s):0;
    for(int probe=0;probe<4;probe++){
        const Bytef *p=s->window+cur;
        unsigned k=0;
        while(n-k>=8){
            uint64_t x,y;
            memcpy(&x,scan+k,8);memcpy(&y,p+k,8);
            if(x!=y){
                k+=__builtin_ctzll(x^y)/8;
                break;
            }
            k+=8;
        }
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
