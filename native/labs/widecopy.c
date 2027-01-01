// Exercise the private decoder with short and long overlapping DEFLATE
// matches. Both input and output allocations end at the declared length.
#define RP_WIDE_COPY
#include "../raptor/verified/io/private_decoder.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <zlib.h>

static void progress(void *context, size_t written){
    assert(written<=*(size_t*)context);
}

int main(void){
    unsigned seed=707;
    const unsigned periods[]={1,2,3,7,8,15,16,31,32,33,39,40,63,64,65,127,255,257,4095,32700};
    const unsigned sizes[]={297,298,299,300,301,511,512,513,2048,65537,262143};
    unsigned count=0;
    for(size_t i=0;i<sizeof(periods)/sizeof(*periods);i++)
    for(size_t j=0;j<sizeof(sizes)/sizeof(*sizes);j++){
        size_t n=sizes[j],d=periods[i];
        unsigned char *src=malloc(n),*dst=malloc(n);
        assert(src&&dst);
        for(size_t k=0;k<n;k++){
            seed=seed*1664525u+1013904223u;
            src[k]=k<d||k+80>=n?(unsigned char)(seed>>24):src[k-d];
        }
        z_stream z={0};
        assert(deflateInit2(&z,1,Z_DEFLATED,-15,8,Z_DEFAULT_STRATEGY)==Z_OK);
        z.next_in=src;z.avail_in=n;
        z.avail_out=deflateBound(&z,n);
        unsigned char *packed=malloc(z.avail_out);
        assert(packed);
        z.next_out=packed;
        assert(deflate(&z,Z_FINISH)==Z_STREAM_END);
        size_t bytes=z.total_out;
        assert(deflateEnd(&z)==Z_OK);
        packed=realloc(packed,bytes);
        assert(packed);
        struct rp_decoder decoder={0};
        size_t read=0,written=0;
        assert(deflate_decompress_default(&decoder,packed,bytes,dst,n,&read,&written,
                       progress,&n)==LIBDEFLATE_SUCCESS);
        assert(read==bytes&&written==n&&!memcmp(src,dst,n));
        free(dst);
        dst=malloc(--n);
        assert(dst);
        assert(deflate_decompress_default(&decoder,packed,bytes,dst,n,&read,&written,
                       progress,&n)!=LIBDEFLATE_SUCCESS);
        free(src);free(dst);free(packed);
        count++;
    }
    printf("PASS %u private decodes and undersized destination checks\n",count);
}
