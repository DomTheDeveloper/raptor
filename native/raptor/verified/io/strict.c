// The pinned raw deflater owns the dictionary. Redirect only its completed
// block callback, keeping all match decisions and block boundaries intact.
#define _GNU_SOURCE
#define _tr_flush_block rp_post_block
#include "../../../upstream/zlib/deflate.c"
#undef _tr_flush_block
extern void ZLIB_INTERNAL _tr_flush_block(deflate_state *,charf *,ulg,int);
#include "gzinput.h"
#include "parallel.h"

enum { QUEUED=3, SYMBOLS=3*(1<<14) }; // memLevel 8
struct TokenBlock {
    ct_data lit[L_CODES],dist[D_CODES];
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
            memcpy(d->dyn_ltree,b->lit,sizeof b->lit);
            memcpy(d->dyn_dtree,b->dist,sizeof b->dist);
            d->sym_next=b->used;
            memcpy(d->sym_buf,b->symbols,b->used);
            // The carry bits between blocks stay with this one encoder.
            _tr_flush_block(d,b->stored?(char*)b->raw:NULL,b->length,b->last);
            if(fwrite(d->pending_buf,1,d->pending,stdout)!=d->pending)q->failed=1;
            d->pending=0;
        }
        release_slot(&q->space);
    }
}
void ZLIB_INTERNAL rp_post_block(deflate_state *s,charf *buf,ulg len,int last){
    struct Tokens *q=s->strm->opaque;
    if(!q){_tr_flush_block(s,buf,len,last);return;}
    acquire(&q->space);
    struct TokenBlock *b=q->blocks+q->next;
    q->next=(q->next+1)%QUEUED;
    b->length=len;b->last=last;b->used=s->sym_next;
    memcpy(b->lit,s->dyn_ltree,sizeof b->lit);
    memcpy(b->dist,s->dyn_dtree,sizeof b->dist);
    memcpy(b->symbols,s->sym_buf,b->used);
    b->stored=buf&&len<=sizeof b->raw;
    if(b->stored)memcpy(b->raw,buf,len);
    release_slot(&q->ready);
    _tr_init(s);
}
static void start_tokens(z_stream *z){
    if(!(cfg.policy&RP_TOKENS)||parallelism()<3||z->opaque||
       z->state->sym_end>SYMBOLS)return;
    struct Tokens *q=calloc(1,sizeof *q);
    if(!q)return;
    if(deflateInit2(&q->encoder,1,Z_DEFLATED,-15,8,Z_DEFAULT_STRATEGY)!=Z_OK)goto fail;
    if(sem_init(&q->ready,0,0))goto close;
    if(sem_init(&q->space,0,QUEUED))goto destroy;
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
    acquire(&q->space);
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
#define RP_STRICT
#include "gz.c"
