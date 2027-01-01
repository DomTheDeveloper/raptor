#pragma once
// While decoding a single member, the DEFLATE history still owns the last
// 32 KiB of output. Release only complete pairs strictly behind that window.
// No output leaves this speculative path before the input trailer validates.
struct Producer {
    struct Batch *batch;
    unsigned released;
    uint32_t crc;
};
static void release_pairs(void *arg,size_t written){
    struct Producer *p=arg;
    size_t step=2u*cfg.first;
    while(p->released<p->batch->count&&step*(p->released+1)+32768<=written){
        unsigned id=p->released++;
        U *pair=p->batch->data+id*step;
        // Digest the original pair before the worker can transform it.
        p->crc=libdeflate_crc32(p->crc,pair,step);
        release_slot(p->batch->ready+id);
    }
}
static int early_members(FILE *file,unsigned lanes){
    struct stat st;
    int fd=fileno(file);
    if(fstat(fd,&st)||!S_ISREG(st.st_mode)||st.st_size<18||st.st_size>(8<<20))return 0;
    uint32_t n;
    if(pread(fd,&n,4,st.st_size-4)!=4)return 0;
    unsigned step=2*cfg.first;
    if(n<(4u<<20)||n>(16u<<20)||n%step||n/step>128||n<st.st_size)return 0;
    struct Member jobs[MAX_JOBS]={0};
    sem_t ready[128];
    struct Batch b={.count=n/step,.ready=ready};
    struct Producer producer={.batch=&b};
    size_t bytes=(size_t)st.st_size;
    U *src=malloc(bytes);
    unsigned initialized=0;
    int result=0;
    if(!src||pread(fd,src,bytes,0)!=(ssize_t)bytes||memcmp(src,"\037\213\010",3)||
       (src[3]&~9))goto done;
    const U *begin=src+10,*trailer=src+bytes-8;
    if(src[3]&8){
        const U *end=memchr(begin,0,trailer-begin);
        if(!end)goto done;
        begin=end+1;
    }
    b.data=scratch_alloc(n);
    if(begin>=trailer||!b.data)goto done;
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
    struct rp_decoder decoder={0};
    size_t read=0,written=0,compressed=(size_t)(trailer-begin);
    int valid=deflate_decompress_default(&decoder,begin,compressed,b.data,n,
                           &read,&written,release_pairs,&producer)==LIBDEFLATE_SUCCESS
              &&read==compressed&&written==n;
    if(valid){
        unsigned offset=producer.released*step;
        uint32_t crc=libdeflate_crc32(producer.crc,b.data+offset,n-offset);
        valid=crc==get_unaligned_le32(trailer)&&n==get_unaligned_le32(trailer+4);
    }
    if(!valid)atomic_store(&b.cancelled,1);
    for(unsigned i=producer.released;i<b.count;i++)release_slot(ready+i);
    if(valid)compress_batch(jobs+lanes-1);
    for(unsigned i=0;i+1<lanes;i++)finish(&jobs[i].worker);
    if(!valid)goto done;
    for(unsigned i=0;i<b.count;i++)if(!atomic_load(&b.lengths[i]))goto done;
    result=-1;
    drain_ready(&b);
    if(!b.failed&&b.published==b.count&&!fflush(stdout)&&!ferror(stdout))result=1;
done:
    for(unsigned i=0;i<lanes;i++){
        shutdown_worker(&jobs[i].worker);
        if(jobs[i].compressor)libdeflate_free_compressor(jobs[i].compressor);
    }
    while(initialized)sem_destroy(ready+--initialized);
    free(b.out);free(b.data);free(src);
    return result;
}
