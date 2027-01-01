#define _GNU_SOURCE
#include "../../../upstream/zlib/deflate.c"
#include "gzinput.h"
#include "parallel.h"

enum { QUEUED=3, SYMBOLS=3*(1<<14) }; // memLevel 8
struct TokenBlock {
    unsigned used;
    ulg length;
    int last,stored;
    U symbols[SYMBOLS],raw[65535];
};
struct Tokens {
    struct Worker worker;
    z_stream encoder;
    sem_t ready,space;
    unsigned next;
    int failed;
    struct TokenBlock blocks[QUEUED];
};
static void emit_blocks(void *arg){
    struct Tokens *q=arg;
    deflate_state *d=q->encoder.state;
    for(unsigned i=0;;i=(i+1)%QUEUED){
        acquire(&q->ready);
        struct TokenBlock *b=q->blocks+i;
        if(b->last<0)return;
        if(!q->failed){
            // Build the frequency tables here, off the dictionary path.
            // A zero distance is a literal. Otherwise the third byte stores
            // the match length minus three, exactly as in _tr_tally_dist.
            for(unsigned k=0;k<b->used;k+=3){
                unsigned distance=b->symbols[k]+256u*b->symbols[k+1];
                unsigned code=b->symbols[k+2];
                if(!distance)d->dyn_ltree[code].Freq++;
                else{
                    d->dyn_ltree[_length_code[code]+LITERALS+1].Freq++;
                    d->dyn_dtree[d_code(distance-1)].Freq++;
                }
            }
            d->sym_next=b->used;
            // The slot is immutable until the writer returns it.
            d->sym_buf=b->symbols;
            // The carry bits between blocks stay with this one encoder.
            _tr_flush_block(d,b->stored?(char*)b->raw:NULL,b->length,b->last);
            if(fwrite(d->pending_buf,1,d->pending,stdout)!=d->pending)q->failed=1;
            d->pending=0;
        }
        release_slot(&q->space);
    }
}
static void rp_post_block(deflate_state *s,charf *buf,ulg len,int last){
    struct Tokens *q=s->strm->opaque;
    struct TokenBlock *b=q->blocks+q->next;
    q->next=(q->next+1)%QUEUED;
    b->length=len;b->last=last;b->used=s->sym_next;
    b->stored=buf&&len<=sizeof b->raw;
    if(b->stored)memcpy(b->raw,buf,len);
    release_slot(&q->ready);
    acquire(&q->space);
    s->sym_next=0;
}
static void start_tokens(z_stream *z){
    if(!(cfg.policy&RP_TOKENS)||parallelism()<3||z->opaque||
       z->state->sym_end!=SYMBOLS-3||z->state->level!=1||z->state->wrap||
       z->state->w_size!=32768||z->state->hash_bits!=15)return;
    struct Tokens *q=calloc(1,sizeof *q);
    if(!q)return;
    if(deflateInit2(&q->encoder,1,Z_DEFLATED,-15,8,Z_DEFAULT_STRATEGY)!=Z_OK)goto fail;
    if(sem_init(&q->ready,0,0))goto close;
    // Reserve one slot for the producer, even between calls. On failure
    // or completion that slot carries the shutdown marker.
    if(sem_init(&q->space,0,QUEUED-1))goto destroy;
    launch(&q->worker);
    if(q->worker.active){
        z->opaque=q;
        submit(&q->worker,emit_blocks,q);
        return;
    }
    sem_destroy(&q->space);
destroy:
    sem_destroy(&q->ready);
close:
    deflateEnd(&q->encoder);
fail:
    free(q);
}
static int end_tokens(z_stream *z){
    struct Tokens *q=z->opaque;
    if(!q)return 0;
    q->blocks[q->next].last=-1;
    release_slot(&q->ready);
    shutdown_worker(&q->worker);
    int failed=q->failed;
    sem_destroy(&q->space);
    sem_destroy(&q->ready);
    deflateEnd(&q->encoder);
    z->opaque=NULL;
    free(q);
    return failed;
}
#include "tokenize.h"
#define RP_STRICT
#include "gz.c"
