#pragma once
#include "parallel.h"
#include <stdatomic.h>
enum { MAX_SEGMENTS=32 };

// Each raw deflate segment starts with an empty dictionary. For all
// but the final segment insert a byte-aligned empty stored block.
// The last segment alone terminates the stream. One gzip header and trailer
// cover the complete sequence, regardless of the worker count.
struct Segment {
    struct libdeflate_compressor *compressor;
    U *data,*out;
    unsigned n,used;
    uint32_t crc;
    int last;
};
static void deflate_segment(void *arg){
    struct Segment *j=arg;
    const unsigned plane=cfg.first;
    for(unsigned k=0;k<j->n;k+=2*plane)
        if(raptor_inplace(j->data+k,j->data+k+plane,plane))return;
    j->crc=libdeflate_crc32(0,j->data,j->n);
    struct libdeflate_compressor *c=j->compressor;
    if(!c)return;
    size_t cap=libdeflate_deflate_compress_bound(c,j->n);
    size_t len=0;
    if(cap&&cap<=(20u<<20)&&(j->out=malloc(cap+6)))
        len=libdeflate_deflate_compress(c,j->data,j->n,j->out,cap);

    if(!len)return;
    if(j->last){j->used=len;return;}

    // Ask zlib for verified block boundaries. Recycle the consumed input
    // as decode scratch. The unmodified input file remains available.
    z_stream z={0};
    if(inflateInit2(&z,-15)!=Z_OK)return;
    z.next_in=j->out;z.avail_in=len;
    z.next_out=j->data;z.avail_out=j->n;
    size_t start=0;
    for(;;){
        int rc=inflate(&z,Z_BLOCK);
        if(rc!=Z_OK||!(z.data_type&128))break;
        unsigned unused=z.data_type&63;
        if(unused>7||!z.total_in)break;
        size_t end=8*z.total_in-unused;
        if(end<=start||end>len*8)break;
        if(z.data_type&64){
            if(z.avail_out||z.avail_in||!(j->out[start/8]&(1u<<(start%8))))break;
            j->out[start/8]&=~(1u<<(start%8));
            // Zero three header bits and pad to the next byte, then LEN/NLEN.
            if(unused)j->out[len-1]&=(1u<<(8-unused))-1;
            if(unused<3)j->out[len++]=0;
            j->out[len++]=0;j->out[len++]=0;
            j->out[len++]=255;j->out[len++]=255;
            j->used=len;
            break;
        }
        start=end;
    }
    inflateEnd(&z);
}
// The consumer only requires a single valid gzip stream. Split at
// whole pairs so the disjoint jobs need no halo or dictionary exchange.
// One compressor per lane. A failed job leaves its used length at zero.
struct Queue {
    atomic_uint next;
    unsigned count;
    struct Segment jobs[MAX_SEGMENTS];
};
static void compress_segments(void *arg){
    struct Queue *q=arg;
    struct libdeflate_compressor *c=libdeflate_alloc_compressor(cfg.second);
    if(!c)return;
    for(;;){
        unsigned i=atomic_fetch_add_explicit(&q->next,1,memory_order_relaxed);
        if(i>=q->count)break;
        q->jobs[i].compressor=c;
        deflate_segment(q->jobs+i);
    }
    libdeflate_free_compressor(c);
}
// Return zero on a speculative failure. The caller then restarts from
// the original input descriptor. No transformed data is ever reused.
static int split_stream(U *data,unsigned n,unsigned lanes){
    struct Queue q={0};
    struct Worker workers[MAX_JOBS]={0};
    struct Segment *jobs=q.jobs;
    unsigned step=2*cfg.first,count=n/step;
    if(lanes>count)lanes=count;
    unsigned parts=lanes;
    if((cfg.policy&RP_BATCH)&&n>=(4u<<20)){
        parts=(n+(1024u<<10)-1)/(1024u<<10);
        if(parts>count)parts=count;
        if(parts>MAX_SEGMENTS)parts=MAX_SEGMENTS;
    }
    q.count=parts;
    unsigned start=0;
    for(unsigned i=0;i<parts;i++){
        struct Segment *j=jobs+i;
        unsigned limit=parts*2+1;
        unsigned pairs=i+1==parts?count:(unsigned)(((uint64_t)count*2*(i+1)+limit/2)/limit);
        unsigned end=pairs*step;
        j->data=data+start;j->n=end-start;j->last=i+1==parts;
        start=end;
    }
    for(unsigned i=0;i<lanes;i++){
        if(i+1<lanes)launch(workers+i);
        submit(workers+i,compress_segments,&q);
    }
    for(unsigned i=0;i<lanes;i++)shutdown_worker(workers+i);
    int result=0;
    uint32_t trailer[2]={0,n};
    unsigned valid=1;
    for(unsigned i=0;i<parts;i++){
        struct Segment *j=jobs+i;
        if(!j->used)valid=0;
        trailer[0]=crc32_combine(trailer[0],j->crc,j->n);
    }
    if(valid){
        // The native target is little endian Linux x86-64.
        U header[]={31,139,8,0,0,0,0,0,cfg.second==1?4:cfg.second==9?2:0,3};
        result=-1;
        if(fwrite(header,1,sizeof header,stdout)!=sizeof header)goto done;
        for(unsigned i=0;i<parts;i++){
            struct Segment *j=jobs+i;
            if(fwrite(j->out,1,j->used,stdout)!=j->used)goto done;
        }
        if(fwrite(trailer,1,sizeof trailer,stdout)==sizeof trailer&&
           !fflush(stdout)&&!ferror(stdout))result=1;
    }
done:
    for(unsigned i=0;i<parts;i++)free(jobs[i].out);
    return result;
}
