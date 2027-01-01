#pragma once
#include "early.h"
static int early_members(FILE *file,unsigned lanes){
    struct Early e={0};
    if(!open_early(file,&e))return 0;
    unsigned step=2*cfg.first,initialized=0;
    struct Member jobs[MAX_JOBS]={0};
    sem_t ready[128];
    struct Batch b={.writer=PTHREAD_MUTEX_INITIALIZER,.count=e.n/step,.ready=ready,.data=e.data};
    struct Producer producer={.data=e.data,.ready=ready,.count=b.count};
    for(unsigned i=0;i<b.count;i++)producer.ends[i]=(i+1)*step;
    int result=0;
    for(;initialized<b.count;initialized++)
        if(sem_init(ready+initialized,0,0))goto done;
    for(unsigned i=0;i<lanes;i++){
        struct Member *m=jobs+i;
        m->compressor=libdeflate_alloc_compressor(cfg.second);
        if(!m->compressor)goto done;
        m->cap=libdeflate_gzip_compress_bound(m->compressor,step);
        if(!m->cap||m->cap>(20u<<20)/b.count)goto done;
        m->batch=&b;
        if(!i){
            b.cap=m->cap;
            b.out=malloc(b.cap*b.count);
            if(!b.out)goto done;
        }
        if(b.cap!=m->cap)goto done;
        if(i+1<lanes)launch(&m->worker);
    }
    for(unsigned i=0;i+1<lanes;i++)
        if(jobs[i].worker.active)submit(&jobs[i].worker,compress_batch,jobs+i);
    int valid=inflate_early(&e,&producer);
    if(!valid)atomic_store(&b.cancelled,1);
    else atomic_store(&b.verified,1);
    for(unsigned i=producer.released;i<b.count;i++)release_slot(ready+i);
    if(valid)compress_batch(jobs+lanes-1);
    for(unsigned i=0;i+1<lanes;i++)finish(&jobs[i].worker);
    if(!valid)goto done;
    // A verified prefix may already be published. Never replay after a short write.
    result=-1;
    drain_ready(&b);
    if(!b.failed&&b.published==b.count&&!fflush(stdout)&&!ferror(stdout))result=1;
done:
    for(unsigned i=0;i<lanes;i++){
        shutdown_worker(&jobs[i].worker);
        if(jobs[i].compressor)libdeflate_free_compressor(jobs[i].compressor);
    }
    while(initialized)sem_destroy(ready+--initialized);
    pthread_mutex_destroy(&b.writer);
    free(b.out);free(b.data);free(e.src);
    return result;
}
