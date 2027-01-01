#pragma once
#include "contract.h"
#include <zlib.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define cfg raptor_schedule
#define CAP 65536
struct Stream {z_stream in,out;FILE*file;U src[CAP],dst[CAP];int end;};
// Exactly n decompressed bytes, or clean EOF before the start of a record.
// Refuse raw passthrough, truncated streams, partial records and trailing junk.
static int take(struct Stream*s,U*p,unsigned n){
    z_stream*z=&s->in;z->next_out=p;z->avail_out=n;
    while(z->avail_out){
        if(!z->avail_in){
            z->avail_in=fread(s->src,1,CAP,s->file);z->next_in=s->src;
            if(!z->avail_in)return !ferror(s->file)&&s->end&&z->avail_out==n?0:-1;
        }
        if(s->end){
            if(inflateReset(z)!=Z_OK)return -1;
            s->end=0;
        }
        int rc=inflate(z,Z_NO_FLUSH);
        if(rc==Z_STREAM_END)s->end=1;
        else if(rc!=Z_OK)return -1;
    }
    return 1;
}
