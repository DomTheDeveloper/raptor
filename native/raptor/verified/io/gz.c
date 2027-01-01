#define _GNU_SOURCE
#include "gzinput.h"
static int push(struct Stream*s,U*p,unsigned n){
#ifdef RP_STRICT
    if(s->out.opaque)return tokenize(&s->out,p,n);
#endif
    z_stream*z=&s->out;z->next_in=p;z->avail_in=n;
    do{
        int rc=deflate(z,n?Z_NO_FLUSH:Z_FINISH);
        if(rc!=Z_OK&&rc!=Z_STREAM_END)return -1;
        if(!z->avail_out||rc==Z_STREAM_END){
            unsigned len=CAP-z->avail_out;
            if(fwrite(s->dst,1,len,stdout)!=len)return -1;
            z->next_out=s->dst;z->avail_out=CAP;
        }
        if(rc==Z_STREAM_END)return 0;
    }while(!n||z->avail_in);
    return 0;
}
#ifdef FAST_GZIP
#include "block.h"
static int encode(FILE*);
#else
#include "encode.h"
#endif
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int result=3;
    struct Stream*s=calloc(1,sizeof *s);
    U *a=malloc(cfg.first),*b=malloc(cfg.tile);
    if(!s||!a||!b)goto done;
    s->file=fopen(argv[1],"rb");
    if(!s->file)goto done;
#ifdef FAST_GZIP
    int rc=encode(s->file);
    if(rc){if(rc>0)result=0;goto done;}
#endif
    if(inflateInit2(&s->in,31)!=Z_OK)goto done;
    int bits=31;
#ifndef FAST_GZIP
    if(cfg.first>=65536&&parallelism()>1)bits=-15;
#endif
    if(deflateInit2(&s->out,(int)cfg.second,Z_DEFLATED,bits,8,Z_DEFAULT_STRATEGY)!=Z_OK)goto done;
    s->out.next_out=s->dst;s->out.avail_out=CAP;
#ifdef FAST_GZIP
    int status=0;
#else
    uint32_t footer[2]={0};
    int status=bits<0?overlap_pairs(s,footer):0;
    if(!status&&bits<0){
        // Queue setup failed without consuming input or publishing the header.
        deflateEnd(&s->out);
        memset(&s->out,0,sizeof s->out);
        if(deflateInit2(&s->out,(int)cfg.second,Z_DEFLATED,31,8,Z_DEFAULT_STRATEGY)!=Z_OK)goto done;
        s->out.next_out=s->dst;s->out.avail_out=CAP;
    }
#endif
    if(status<0)goto done;
    unsigned seen=status>0;
    if(!status)for(;;){
        int rc=take(s,a,cfg.first);
        if(rc<0)goto done;
        if(!rc)break;
        for(unsigned j=0;j<cfg.first;j+=cfg.tile){
            unsigned len=cfg.first-j<cfg.tile?cfg.first-j:cfg.tile;
            // Symmetric maps can keep the second result in a without
            // copying it back after each tile, even in the serial path.
#ifdef RP_STRICT
            int swap=!cfg.reverse&&(cfg.policy&RP_SYMMETRIC);
#else
            int swap=0;
#endif
            if(take(s,b,len)!=1||raptor_inplace(swap?b:a+j,swap?a+j:b,len))goto done;
            if(!cfg.reverse&&!swap){
                // Retain the second output in the first plane's consumed region.
                if(push(s,a+j,len))goto done;
                memcpy(a+j,b,len);
            }else if(push(s,b,len))goto done;
        }
        if(push(s,a,cfg.first))goto done;
        seen=1;
    }
    if(!seen||push(s,NULL,0))goto done;
#ifdef RP_STRICT
    if(end_tokens(&s->out))goto done;
#endif
#ifndef FAST_GZIP
    if(status&&fwrite(footer,1,sizeof footer,stdout)!=sizeof footer)goto done;
#endif
    if(!fflush(stdout)&&!ferror(stdout))result=0;
done:
    if(s){
#ifdef RP_STRICT
        end_tokens(&s->out);
#endif
        if(s->out.state)deflateEnd(&s->out);
        if(s->in.state)inflateEnd(&s->in);
        if(s->file)fclose(s->file);
    }
    free(a);free(b);free(s);
    if(result)fprintf(stderr,"invalid gzip stream, plane or output\n");
    return result;
}
