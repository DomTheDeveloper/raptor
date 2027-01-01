// Included inside the pinned zlib trees.c for the native queue only.
// The queue owns a separate symbol array and a fresh 64 KiB output region.
// A fixed block costs at most 31 bits per token (8+5+5+13), plus the
// header and EOB. A dynamic block is chosen only if its rounded size is
// smaller. Even with carry bits, 16383 tokens leave >2 KiB of slack.
#include <stdint.h>
#include <string.h>
static void pack_tokens(deflate_state *s,const ct_data *lit,const ct_data *dist){
    bi_flush(s);
    uint64_t bits=s->bi_buf;
    unsigned n=s->bi_valid;
    Bytef *p=s->pending_buf+s->pending;
    for(unsigned i=0;i<s->sym_next;i+=3){
        unsigned d=s->sym_buf[i]|((unsigned)s->sym_buf[i+1]<<8);
        unsigned v=s->sym_buf[i+2];
        uint64_t code;
        unsigned len;
        if(!d){
            code=lit[v].Code;
            len=lit[v].Len;
        }else{
            unsigned l=_length_code[v],k=d_code(d-1);
            const ct_data *a=lit+LITERALS+1+l,*b=dist+k;
            // Length 258 has no extra bits and a placeholder base of zero.
            uint64_t x=a->Code|((uint64_t)(v==255?0:v-base_length[l])<<a->Len);
            uint64_t y=b->Code|((uint64_t)(d-1-base_dist[k])<<b->Len);
            unsigned split=a->Len+extra_lbits[l];
            code=x|(y<<split);
            len=split+b->Len+extra_dbits[k];
        }
        // At most 7 carry bits and 15+5+15+13 new bits. Commit whole
        // bytes only, overwriting the speculative suffix on the next store.
        bits|=code<<n;
        n+=len;
        memcpy(p,&bits,sizeof bits);
        p+=n>>3;
        bits>>=n&~7u;
        n&=7;
    }
    s->pending=(ulg)(p-s->pending_buf);
    s->bi_buf=(ush)bits;
    s->bi_valid=(int)n;
    send_code(s,END_BLOCK,lit);
}
