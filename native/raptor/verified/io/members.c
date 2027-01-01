#define _GNU_SOURCE
#include "gzinput.h"
struct libdeflate_compressor;
extern struct libdeflate_compressor *libdeflate_alloc_compressor(int);
extern void libdeflate_free_compressor(struct libdeflate_compressor *);
extern size_t libdeflate_gzip_compress_bound(struct libdeflate_compressor *, size_t);
extern size_t libdeflate_gzip_compress(struct libdeflate_compressor *,const void*,size_t,void*,size_t);
#include "block.h"
#include "parallel.h"

struct Member {
    struct Worker worker;
    struct libdeflate_compressor *compressor;
    U *input,*output;
    size_t cap,len;
};
static void compress_pair(void *arg){
    struct Member *m=arg;
    unsigned n=cfg.first;
    m->len=0;
    if(raptor_inplace(m->input+cfg.reverse*n,m->input+(1-cfg.reverse)*n,n))return;
    m->len=libdeflate_gzip_compress(m->compressor,m->input,2*n,m->output,m->cap);
}
static int publish_member(struct Member *m){
    finish(&m->worker);
    return m->len&&fwrite(m->output,1,m->len,stdout)==m->len;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int result=3;
    struct Stream *s=calloc(1,sizeof *s);
    struct Member jobs[MAX_JOBS]={0};
    unsigned n=cfg.first,size=0,offset=0;
    U *blockdata=NULL,*buffers=NULL;
    unsigned lanes=n>=32768?parallelism():1;
    if(!s||!(s->file=fopen(argv[1],"rb")))goto done;
    // With plane placement compiled into stores, a verified whole-member
    // decode can be partitioned into disjoint pairs without another copy.
    if(!cfg.reverse&&!getenv("RAPTOR_STREAM"))blockdata=block(s->file,&size);
    if(blockdata){
        if(size/(2*n)<lanes)lanes=size/(2*n);
    }else{
        buffers=malloc(2*n*lanes);
        if(!buffers||inflateInit2(&s->in,31)!=Z_OK)goto done;
    }
    for(unsigned i=0;i<lanes;i++){
        struct Member *m=&jobs[i];
        m->compressor=libdeflate_alloc_compressor(cfg.second);
        if(!m->compressor)goto done;
        m->cap=libdeflate_gzip_compress_bound(m->compressor,2*n);
        if(!m->cap||!(m->output=malloc(m->cap)))goto done;
        if(i+1<lanes)launch(&m->worker);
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
    free(s);free(buffers);free(blockdata);
    if(result)fprintf(stderr,"invalid gzip stream, plane or output\n");
    return result;
}
