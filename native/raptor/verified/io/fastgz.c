#define _GNU_SOURCE
// Alternative single-member format. The sink only requires payload identity.
// A failed speculation before publishing bytes can always take the stream path.
#define FAST_GZIP
#include "level1.h"
#include "private_decoder.h"
#include "gz.c"
#include "segments.h"
static int encode(FILE *file){
    if(cfg.reverse)return 0;
    unsigned lanes=parallelism();
    if((cfg.policy&RP_RELEASE)&&(cfg.policy&RP_JOIN)&&lanes>1&&cfg.second==1){
        struct Early e={0};
        if(open_early(file,&e)){
            int rc=split_stream(e.data,e.n,lanes,&e);
            free(e.data);free(e.src);
            if(rc)return rc;
        }
    }
    unsigned n=0;
    U *data=block(file,&n);
    if(!data)return 0;
    if((cfg.policy&RP_JOIN)&&lanes>1&&n>=(2u<<20)&&cfg.second==1){
        int rc=split_stream(data,n,lanes,NULL);
        free(data);return rc;
    }
    struct libdeflate_compressor *c=libdeflate_alloc_compressor(cfg.second);
    int result=0;
    U *out=NULL;
    if(!c)goto done;
    for(unsigned j=0;j<n;j+=2*cfg.first){
        if(raptor_inplace(data+j,data+j+cfg.first,cfg.first)){result=-1;goto done;}
    }
    size_t cap=libdeflate_gzip_compress_bound(c,n);
    if(!cap||cap>(20u<<20)||!(out=malloc(cap)))goto done;
    size_t len=libdeflate_gzip_compress(c,data,n,out,cap);
    if(len)result=(fwrite(out,1,len,stdout)==len&&!fflush(stdout)&&!ferror(stdout))?1:-1;
done:
    free(out);free(data);
    if(c)libdeflate_free_compressor(c);
    return result;
}
