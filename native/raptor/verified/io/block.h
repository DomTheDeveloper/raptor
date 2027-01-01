#pragma once
#include "inflate.h"
#include "scratch.h"
#include <sys/stat.h>
#include <unistd.h>
// Speculate on a single regular member. Size hints are untrusted and capped.
// pread leaves the fallback FILE at offset zero even on failure.
static U *block(FILE *file,unsigned *length){
    int fd=fileno(file);struct stat st;
    if(getenv("RAPTOR_SMALL")||fstat(fd,&st)||!S_ISREG(st.st_mode)||
       st.st_size<18||st.st_size>(8<<20))return NULL;
    size_t bytes=st.st_size;
    U tail[4];
    if(pread(fd,tail,4,bytes-4)!=4)return NULL;
    size_t n=tail[0]|(tail[1]<<8)|(tail[2]<<16)|((uint32_t)tail[3]<<24);
    if(n<65536||n>(16<<20)||n%(2*cfg.first)||n<bytes)return NULL;
    U *src=malloc(bytes),*out=scratch_alloc(n);
    struct libdeflate_decompressor *d=libdeflate_alloc_decompressor();
    size_t read=0,written=0;
    int ok=d&&src&&out&&pread(fd,src,bytes,0)==(ssize_t)bytes&&
           !(src[3]&~9)&&!libdeflate_gzip_decompress_ex(d,src,bytes,out,n,&read,&written)&&
           read==bytes&&written==n;
    if(d)libdeflate_free_decompressor(d);
    free(src);
    if(!ok){free(out);return NULL;}
    *length=n;return out;
}
