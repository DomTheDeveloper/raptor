#pragma once
// A speculative read never moves the fallback stream. Accept only a
// bounded member, optionally named, with an integral number of plane pairs.
struct Early {
    U *src,*data;
    const U *begin,*trailer;
    unsigned n;
};
static int open_early(FILE *file,struct Early *e){
    struct stat st;
    int fd=fileno(file);
    if(fstat(fd,&st)||!S_ISREG(st.st_mode)||st.st_size<18||st.st_size>(8<<20))return 0;
    uint32_t n;
    if(pread(fd,&n,4,st.st_size-4)!=4)return 0;
    unsigned step=2*cfg.first;
    if(n<(4u<<20)||n>(16u<<20)||n%step||n/step>128||n<st.st_size)return 0;
    size_t bytes=(size_t)st.st_size;
    U *src=malloc(bytes);
    if(!src||pread(fd,src,bytes,0)!=(ssize_t)bytes||memcmp(src,"\037\213\010",3)||
       (src[3]&~9))goto fail;
    const U *begin=src+10,*trailer=src+bytes-8;
    if(src[3]&8){
        const U *end=memchr(begin,0,trailer-begin);
        if(!end)goto fail;
        begin=end+1;
    }
    e->data=scratch_alloc(n);
    if(begin>=trailer||!e->data)goto fail;
    e->begin=begin;e->trailer=trailer;e->src=src;e->n=n;
    return 1;
fail:
    free(e->data);free(src);
    return 0;
}
// Release complete ranges outside the last 32 KiB of DEFLATE history.
// CRC the original contents before giving workers exclusive write access.
struct Producer {
    U *data;
    sem_t *ready;
    unsigned count,released,offset,ends[128];
    uint32_t crc;
};
static void release_ranges(void *arg,size_t written){
    struct Producer *p=arg;
    while(p->released<p->count&&p->ends[p->released]+32768<=written){
        unsigned end=p->ends[p->released];
        p->crc=libdeflate_crc32(p->crc,p->data+p->offset,end-p->offset);
        p->offset=end;
        release_slot(p->ready+p->released++);
    }
}
static int inflate_early(const struct Early *e,struct Producer *p){
    struct rp_decoder decoder={0};
    size_t read=0,written=0,compressed=(size_t)(e->trailer-e->begin);
    if(deflate_decompress_default(&decoder,e->begin,compressed,e->data,e->n,
                   &read,&written,release_ranges,p)!=LIBDEFLATE_SUCCESS||
       read!=compressed||written!=e->n)return 0;
    uint32_t crc=libdeflate_crc32(p->crc,e->data+p->offset,e->n-p->offset);
    return crc==get_unaligned_le32(e->trailer)&&e->n==get_unaligned_le32(e->trailer+4);
}
