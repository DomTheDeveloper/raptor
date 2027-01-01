#pragma once
#include "parallel.h"
#include <stdatomic.h>

// One ordered writer owns the zlib stream and stdout. Queue several pairs
// so a delayed producer wakeup need not stall an otherwise runnable writer.
enum { DEPTH=4 };
struct Encoder {
    struct Stream *stream;
    U *planes[DEPTH];
    sem_t ready,space;
    atomic_int failed;
};
static int write_pair(struct Stream *s,U *x){
    U *y=x+cfg.first;
    U *first=cfg.reverse?y:x,*second=cfg.reverse?x:y;
    // Keep the original tile boundaries and flush policy for byte replay.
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
        if(write_pair(e->stream,p)){
            atomic_store(&e->failed,1);
            release_slot(&e->space);
            return;
        }
        release_slot(&e->space);
    }
}
// Return 0 only before consuming input, so the serial fallback can run.
static int overlap_pairs(struct Stream *s){
    if(cfg.first<65536||parallelism()<2)return 0;
    struct Worker worker={0};
    struct Encoder e={.stream=s};
    U *slots=malloc(DEPTH*2u*cfg.first);
    if(!slots)return 0;
    int result=0,seen=0;
    if(sem_init(&e.ready,0,0))goto cleanup;
    if(sem_init(&e.space,0,DEPTH))goto destroy_ready;
    launch(&worker);
    if(worker.active){
        submit(&worker,drain_queue,&e);
        result=-1;
        for(unsigned i=0;;i=(i+1)%DEPTH){
            acquire(&e.space);
            if(atomic_load(&e.failed))break;
            U *x=slots+i*2u*cfg.first,*y=x+cfg.first;
            int rc=take(s,x,cfg.first);
            if(rc!=1||take(s,y,cfg.first)!=1||raptor_inplace(x,y,cfg.first)){
                if(!rc&&seen)result=1;
                e.planes[i]=NULL;
                release_slot(&e.ready);
                break;
            }
            e.planes[i]=x;
            release_slot(&e.ready);
            seen=1;
        }
        shutdown_worker(&worker);
        if(atomic_load(&e.failed))result=-1;
    }
    sem_destroy(&e.space);
destroy_ready:
    sem_destroy(&e.ready);
cleanup:
    free(slots);
    return result;
}
