#define _GNU_SOURCE
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wsign-compare"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#include "../../../upstream/deflate/lib/lib_common.h"
#define libdeflate_decompressor rp_decoder
#include "../../../upstream/deflate/lib/decoder.h"
#undef libdeflate_decompressor
#pragma GCC diagnostic pop
#include "gzinput.h"
#include "block.h"
#include "parallel.h"
#include <stdatomic.h>

// Independent jobs claim a pair once. Each writes to a distinct output
// slot, so a slow pair never delays dispatch to an idle compressor.
struct Batch {
    atomic_uint next;
    unsigned count;
    sem_t *ready;
    atomic_int cancelled;
    U *data,*out;
    size_t cap;
    atomic_size_t lengths[256];
    pthread_mutex_t writer;
    unsigned published;
    int failed;
};

struct Member {
    struct Worker worker;
    struct libdeflate_compressor *compressor;
    U *input,*output;
    size_t cap,len;
    struct Batch *batch;
};
static void compress_pair(void *arg){
    struct Member *m=arg;
    unsigned n=cfg.first;
    m->len=0;
    if(raptor_inplace(m->input+cfg.reverse*n,m->input+(1-cfg.reverse)*n,n))return;
    m->len=libdeflate_gzip_compress(m->compressor,m->input,2*n,m->output,m->cap);
}
static void drain_ready(struct Batch *b){
    while(!b->failed&&b->published<b->count){
        unsigned i=b->published;
        size_t len=atomic_load_explicit(&b->lengths[i],memory_order_acquire);
        if(!len)break;
        if(fwrite(b->out+i*b->cap,1,len,stdout)!=len)b->failed=1;
        else b->published++;
    }
}
static void compress_batch(void *arg){
    struct Member *m=arg;
    struct Batch *b=m->batch;
    for(;;){
        unsigned id=atomic_fetch_add_explicit(&b->next,1,memory_order_relaxed);
        if(id>=b->count)return;
        if(b->ready){
            acquire(b->ready+id);
            if(atomic_load(&b->cancelled))return;
        }
        m->input=b->data+id*2*cfg.first;
        m->output=b->out+id*b->cap;
        compress_pair(m);
        atomic_store_explicit(&b->lengths[id],m->len,memory_order_release);
        // A ready prefix can drain while other threads encode. Never
        // wait for the writer on a worker. A final drain follows the joins.
        if(!b->ready&&(cfg.policy&RP_BATCH)&&!pthread_mutex_trylock(&b->writer)){
            drain_ready(b);
            pthread_mutex_unlock(&b->writer);
        }
        m->output=NULL;
    }
}
static int publish_member(struct Member *m){
    finish(&m->worker);
    return m->len&&fwrite(m->output,1,m->len,stdout)==m->len;
}
#include "release.h"
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int result=3;
    struct Stream *s=calloc(1,sizeof *s);
    struct Member jobs[MAX_JOBS]={0};
    struct Batch batch={.writer=PTHREAD_MUTEX_INITIALIZER};
    unsigned n=cfg.first,size=0,offset=0;
    U *blockdata=NULL,*buffers=NULL;
    unsigned lanes=n>=32768?parallelism():1;
    if(!s||!(s->file=fopen(argv[1],"rb")))goto done;
    if((cfg.policy&RP_RELEASE)&&lanes>1&&!cfg.reverse&&!getenv("RAPTOR_STREAM")){
        int rc=early_members(s->file,lanes);
        if(rc){if(rc>0)result=0;goto done;}
    }
    // With plane placement compiled into stores, a verified whole-member
    // decode can be partitioned into disjoint pairs without another copy.
    if(!cfg.reverse&&!getenv("RAPTOR_STREAM"))blockdata=block(s->file,&size);
    if(blockdata){
        if(size/(2*n)<lanes)lanes=size/(2*n);
    }else{
        buffers=malloc(2*n*lanes);
        if(!buffers||inflateInit2(&s->in,31)!=Z_OK)goto done;
    }
    batch.count=size/(2*n);batch.data=blockdata;
    for(unsigned i=0;i<lanes;i++){
        struct Member *m=&jobs[i];
        m->compressor=libdeflate_alloc_compressor(cfg.second);
        if(!m->compressor)goto done;
        m->cap=libdeflate_gzip_compress_bound(m->compressor,2*n);
        if(!m->cap)goto done;
        if(!i&&lanes>1&&batch.count>=lanes&&batch.count<=256&&
           m->cap<=(20u<<20)/batch.count){
            batch.cap=m->cap;
            batch.out=malloc(batch.cap*batch.count);
        }
        if(batch.out){
            if(m->cap!=batch.cap)goto done;
            m->batch=&batch;
        }else if(!(m->output=malloc(m->cap)))goto done;
        if(i+1<lanes)launch(&m->worker);
    }
    if(batch.out){
        for(unsigned i=0;i<lanes;i++)submit(&jobs[i].worker,compress_batch,&jobs[i]);
        for(unsigned i=0;i<lanes;i++)finish(&jobs[i].worker);
        drain_ready(&batch);
        if(batch.failed||batch.published!=batch.count)goto done;
        if(!fflush(stdout)&&!ferror(stdout))result=0;
        goto done;
    }
    unsigned head=0,pending=0;
    int seen=0;
    for(;;){
        if(pending==lanes){
            if(!publish_member(&jobs[head]))goto done;
            head=(head+1)%lanes;pending--;
        }
        unsigned id=(head+pending)%lanes;
        struct Member *m=&jobs[id];
        if(blockdata){
            if(offset==size)break;
            m->input=blockdata+offset;offset+=2*n;
        }else{
            m->input=buffers+id*2*n;
            int rc=take(s,m->input+cfg.reverse*n,n);
            if(rc<0)goto done;
            if(!rc)break;
            if(take(s,m->input+(1-cfg.reverse)*n,n)!=1)goto done;
        }
        submit(&m->worker,compress_pair,m);pending++;seen=1;
    }
    while(pending){
        if(!publish_member(&jobs[head]))goto done;
        head=(head+1)%lanes;pending--;
    }
    if(seen&&!fflush(stdout)&&!ferror(stdout))result=0;
done:
    for(unsigned i=0;i<lanes;i++){
        struct Member *m=&jobs[i];
        shutdown_worker(&m->worker);
        if(m->compressor)libdeflate_free_compressor(m->compressor);
        free(m->output);
    }
    if(s){
        if(s->in.state)inflateEnd(&s->in);
        if(s->file)fclose(s->file);
    }
    pthread_mutex_destroy(&batch.writer);
    free(s);free(buffers);free(blockdata);free(batch.out);
    if(result)fprintf(stderr,"invalid gzip stream, plane or output\n");
    return result;
}
