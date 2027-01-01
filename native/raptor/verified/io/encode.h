#pragma once
#include "parallel.h"
#include <stdatomic.h>

// A specialized driver may bind the output checksum to libdeflate.
// Only the producer uses this ABI. zlib still owns its input validation.
#ifdef RP_FAST_CRC
#include "inflate.h"
#define output_crc libdeflate_crc32
#else
#define output_crc crc32
#endif

// One ordered writer owns the zlib stream and stdout. Queue several pairs
// so a delayed producer wakeup need not stall an otherwise runnable writer.
enum { DEPTH=4 };
struct Encoder {
    struct Stream *stream;
    U *planes[DEPTH];
    unsigned reverse[DEPTH];
    sem_t ready,space;
    atomic_int failed;
};
static int write_pair(struct Stream *s,U *x,unsigned reverse){
    U *y=x+cfg.first;
    U *first=reverse?y:x,*second=reverse?x:y;
#ifdef RP_STRICT
    // Only the private parser can coalesce feeds. It retains lookahead and
    // uses the original zlib block boundaries across calls.
    if(s->out.opaque&&!reverse)return push(s,x,2u*cfg.first);
#endif
    // Keep the original tile boundaries for the ordinary deflater.
    for(unsigned j=0;j<cfg.first;j+=cfg.tile){
        unsigned len=cfg.first-j<cfg.tile?cfg.first-j:cfg.tile;
        if(push(s,first+j,len))return -1;
    }
    return push(s,second,cfg.first);
}
static void drain_queue(void *arg){
    struct Encoder *e=arg;
    for(unsigned i=0;;i=(i+1)%DEPTH){
        acquire(&e->ready);
        U *p=e->planes[i];
        if(!p)return;
        if(write_pair(e->stream,p,e->reverse[i])){
            atomic_store(&e->failed,1);
            release_slot(&e->space);
            return;
        }
        release_slot(&e->space);
    }
}
// Return 0 only before consuming input, so the serial fallback can run.
static int overlap_pairs(struct Stream *s,uint32_t footer[2]){
    struct Worker worker={0};
    struct Encoder e={.stream=s};
    U *slots=malloc(DEPTH*2u*cfg.first);
    if(!slots)return 0;
    int result=0,seen=0;
    if(sem_init(&e.ready,0,0))goto cleanup;
    if(sem_init(&e.space,0,DEPTH))goto destroy_ready;
    launch(&worker);
    if(worker.active){
        // Keep zlib's Linux gzip envelope. Account for each transformed
        // plane on the producer so the writer only runs raw deflate.
        U header[]={31,139,8,0,0,0,0,0,cfg.second==1?4:cfg.second==9?2:0,3};
        if(fwrite(header,1,sizeof header,stdout)!=sizeof header){
            result=-1;shutdown_worker(&worker);goto destroy_space;
        }
#ifdef RP_STRICT
        start_tokens(&s->out);
#endif
        submit(&worker,drain_queue,&e);
        result=-1;
        for(unsigned i=0;;i=(i+1)%DEPTH){
            acquire(&e.space);
            if(atomic_load(&e.failed))break;
            U *x=slots+i*2u*cfg.first,*y=x+cfg.first;
            unsigned long before=s->in.total_in;
            int rc=take(s,x,2u*cfg.first);
            // Compressed bytes consumed are a hint only. A member reset
            // may change that estimate. Both layouts always give the same
            // result when the compiler established input symmetry.
            unsigned reverse=cfg.reverse;
            if(!reverse&&(cfg.policy&RP_SYMMETRIC)&&s->out.opaque&&
               s->in.total_in-before<cfg.first/2)reverse=1;
            e.reverse[i]=reverse;
            int swap=reverse!=cfg.reverse;
            if(rc!=1||raptor_inplace(swap?y:x,swap?x:y,cfg.first)){
                if(!rc&&seen)result=1;
                e.planes[i]=NULL;
                release_slot(&e.ready);
                break;
            }
            if(!reverse)footer[0]=output_crc(footer[0],x,2u*cfg.first);
            else{
                footer[0]=output_crc(footer[0],y,cfg.first);
                footer[0]=output_crc(footer[0],x,cfg.first);
            }
            footer[1]+=cfg.first*2u;
            e.planes[i]=x;
            release_slot(&e.ready);
            seen=1;
        }
        shutdown_worker(&worker);
        if(atomic_load(&e.failed))result=-1;
    }
destroy_space:
    sem_destroy(&e.space);
destroy_ready:
    sem_destroy(&e.ready);
cleanup:
    free(slots);
    return result;
}
