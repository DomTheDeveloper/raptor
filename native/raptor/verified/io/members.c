#include "gzinput.h"
struct libdeflate_compressor;
extern struct libdeflate_compressor *libdeflate_alloc_compressor(int);
extern void libdeflate_free_compressor(struct libdeflate_compressor *);
extern size_t libdeflate_gzip_compress_bound(struct libdeflate_compressor *, size_t);
extern size_t libdeflate_gzip_compress(struct libdeflate_compressor *,const void*,size_t,void*,size_t);
// One independently decodable member per complete pair. No concatenation
// copy: inflate directly into the two final offsets, then transform there.
int main(int argc,char**argv){
    if(argc!=2)return 2;
    unsigned n=cfg.first;
    struct libdeflate_compressor*c=libdeflate_alloc_compressor(cfg.second);
    if(!c)return 3;
    size_t cap=libdeflate_gzip_compress_bound(c,2*n);
    U *pair=malloc(2*n),*out=malloc(cap);
    struct Stream*s=calloc(1,sizeof *s);
    int answer=3;
    if(!pair||!out||!s)goto done;
    s->file=fopen(argv[1],"rb");
    if(!s->file||inflateInit2(&s->in,31)!=Z_OK)goto done;
    U *a=pair+cfg.reverse*n,*b=pair+(1-cfg.reverse)*n;
    int seen=0;
    for(;;){
        int rc=take(s,a,n);
        if(rc<0)goto done;
        if(!rc)break;
        if(take(s,b,n)!=1||raptor_inplace(a,b,n))goto done;
        size_t len=libdeflate_gzip_compress(c,pair,2*n,out,cap);
        if(!len||fwrite(out,1,len,stdout)!=len)goto done;
        seen=1;
    }
    if(seen&&!fflush(stdout)&&!ferror(stdout))answer=0;
done:
    if(s){
        if(s->in.state)inflateEnd(&s->in);
        if(s->file)fclose(s->file);
    }
    free(out);free(pair);free(s);libdeflate_free_compressor(c);
    if(answer)fprintf(stderr,"invalid gzip stream, plane or output\n");
    return answer;
}
