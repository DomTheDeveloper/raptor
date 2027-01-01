#pragma once
#include "parallel.h"
#include "early.h"
#include <stdatomic.h>
enum { MAX_SEGMENTS=32 };

// Each raw deflate segment starts with an empty dictionary. For all
// but the final segment insert a byte-aligned empty stored block.
// The last segment alone terminates the stream. One gzip header and trailer
// cover the complete sequence, regardless of the worker count.
struct Segment {
    struct rp_coder *compressor;
    U *data,*out;
    unsigned n,used;
    uint32_t crc;
    int last;
#ifdef RP_DRAIN
    atomic_int complete;
#endif
};
static void deflate_segment(void *arg){
    struct Segment *j=arg;
    const unsigned plane=cfg.first;
    for(unsigned k=0;k<j->n;k+=2*plane)
        if(raptor_inplace(j->data+k,j->data+k+plane,plane))return;
    j->crc=libdeflate_crc32(0,j->data,j->n);
    // A stored block costs five bytes per 65535 bytes plus alignment.
    // Reserve a conservative 1% margin and six bytes for the final join.
    size_t cap=j->n+j->n/100+128;
    j->out=malloc(cap);
    if(j->out)j->used=write_job(j->compressor,j->data,j->n,j->out,cap,j->last);
}
// The consumer only requires a single valid gzip stream. Split at
// whole pairs so the disjoint jobs need no halo or dictionary exchange.
// One compressor per lane. A failed job leaves its used length at zero.
struct Queue {
    atomic_uint next;
    atomic_int cancelled;
    sem_t *ready;
    unsigned count,published;
    int failed;
    struct Segment jobs[MAX_SEGMENTS];
};
// Only the calling thread touches stdout, and only after input validation.
// Workers release ownership of each buffer once and never revisit it.
static void write_prefix(struct Queue *q){
    while(!q->failed&&q->published<q->count){
        struct Segment *j=q->jobs+q->published;
#ifdef RP_DRAIN
        if(!atomic_load_explicit(&j->complete,memory_order_acquire))break;
#endif
        if(!j->used)break;
        if(!q->published){
            U header[]={31,139,8,0,0,0,0,0,cfg.second==1?4:cfg.second==9?2:0,3};
            if(fwrite(header,1,sizeof header,stdout)!=sizeof header){q->failed=1;break;}
        }
        if(fwrite(j->out,1,j->used,stdout)!=j->used){q->failed=1;break;}
        free(j->out);
        j->out=NULL;
        q->published++;
    }
}
static void run_segments(struct Queue *q,int caller){
#ifndef RP_DRAIN
    (void)caller;
#endif
    struct rp_coder *c=new_coder();
    if(!c)return;
    for(;;){
#ifdef RP_DRAIN
        if(caller)write_prefix(q);
#endif
        unsigned i=atomic_fetch_add_explicit(&q->next,1,memory_order_relaxed);
        if(i>=q->count)break;
        if(q->ready){
            acquire(q->ready+i);
            if(atomic_load(&q->cancelled))break;
        }
        q->jobs[i].compressor=c;
        deflate_segment(q->jobs+i);
#ifdef RP_DRAIN
        atomic_store_explicit(&q->jobs[i].complete,1,memory_order_release);
#endif
    }
    free(c);
}
static void compress_segments(void *arg){run_segments(arg,0);}
// Return zero on a speculative failure. The caller then restarts from
// the original input descriptor. No transformed data is ever reused.
static int split_stream(U *data,unsigned n,unsigned lanes,const struct Early *e){
    struct Queue q={0};
    struct Worker workers[MAX_JOBS]={0};
    struct Segment *jobs=q.jobs;
    unsigned step=2*cfg.first,count=n/step;
    if(lanes>count)lanes=count;
    unsigned parts=lanes;
    if((cfg.policy&RP_BATCH)&&n>=(4u<<20)){
        parts=(n+(1024u<<10)-1)/(1024u<<10);
        if(parts>count)parts=count;
        if(parts>MAX_SEGMENTS)parts=MAX_SEGMENTS;
    }
    q.count=parts;
    sem_t ready[MAX_SEGMENTS];
    struct Producer producer={.data=data,.count=parts,.ready=ready};
    if(e){
        for(unsigned i=0;i<parts;i++)if(sem_init(ready+i,0,0)){
            while(i)sem_destroy(ready+--i);
            return 0;
        }
        q.ready=ready;
    }
    unsigned start=0;
    for(unsigned i=0;i<parts;i++){
        struct Segment *j=jobs+i;
        unsigned limit=parts;
        unsigned pairs=i+1==parts?count:(unsigned)(((uint64_t)count*(i+1)+limit/2)/limit);
        unsigned end=pairs*step;
        j->data=data+start;j->n=end-start;j->last=i+1==parts;
        producer.ends[i]=end;
        start=end;
    }
    for(unsigned i=0;i+1<lanes;i++){
        launch(workers+i);
        if(workers[i].active)submit(workers+i,compress_segments,&q);
    }
    if(e){
        if(!inflate_early(e,&producer))atomic_store(&q.cancelled,1);
        for(unsigned i=producer.released;i<parts;i++)release_slot(ready+i);
    }
    if(!atomic_load(&q.cancelled))run_segments(&q,1);
    for(unsigned i=0;i+1<lanes;i++)shutdown_worker(workers+i);
    if(e)for(unsigned i=0;i<parts;i++)sem_destroy(ready+i);
    int result=0;
    uint32_t trailer[2]={0,n};
    unsigned valid=!atomic_load(&q.cancelled);
    for(unsigned i=0;i<parts;i++){
        struct Segment *j=jobs+i;
        if(!j->used)valid=0;
        trailer[0]=crc32_combine(trailer[0],j->crc,j->n);
    }
    // A failed speculation can only be replayed before the first write.
    if(valid)write_prefix(&q);
    if(q.failed||q.published)result=-1;
    if(valid&&!q.failed&&q.published==parts&&
       fwrite(trailer,1,sizeof trailer,stdout)==sizeof trailer&&
       !fflush(stdout)&&!ferror(stdout))result=1;
    for(unsigned i=0;i<parts;i++)free(jobs[i].out);
    return result;
}
