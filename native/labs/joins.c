// Exercise raw segment endings independently of gzip framing and input I/O.
#define _GNU_SOURCE
#include "../raptor/verified/io/level1.h"
#include <assert.h>
#include <stdio.h>
#include <zlib.h>

static uint32_t state=245119;
static uint32_t next_value(void){
    state^=state<<13;
    state^=state>>17;
    state^=state<<5;
    return state;
}
int main(void){
    enum {LIMIT=524288};
    u8 *src=malloc(2*LIMIT),*compressed=malloc(3*LIMIT),*out=malloc(2*LIMIT);
    struct rp_coder *c=new_coder();
    assert(src&&compressed&&out&&c);
    const unsigned lens[]={32767,32768,32769,65534,65535,65536,65537,131071,
                           131072,131073,262143,262144,262145,524288};
    for(unsigned trial=0;trial<128;trial++){
        size_t n=trial<sizeof lens/sizeof lens[0]?lens[trial]:32768+next_value()%(LIMIT-32768);
        size_t m=32768+next_value()%(LIMIT-32768);
        unsigned period=1+next_value()%32768;
        for(unsigned i=0;i<n+m;i++){
            switch(trial%5){
            case 0: src[i]=next_value();break;
            case 1: src[i]=0;break;
            case 2: src[i]=i<period?(u8)next_value():src[i-period];break;
            case 3: src[i]=next_value()&7;break;
            default: src[i]=(i/37+i/93)&255;break;
            }
        }
        size_t a=write_job(c,src,n,compressed,n+n/100+128,0);
        assert(a>4&&a<n+n/100+128);
        size_t b=write_job(c,src+n,m,compressed+a,m+m/100+128,1);
        assert(b>0);
        z_stream s={0};
        assert(inflateInit2(&s,-15)==Z_OK);
        s.next_in=compressed;s.avail_in=a+b;
        s.next_out=out;s.avail_out=n+m;
        assert(inflate(&s,Z_FINISH)==Z_STREAM_END);
        assert(!s.avail_in&&!s.avail_out&&!memcmp(src,out,n+m));
        assert(inflateEnd(&s)==Z_OK);
        assert(!write_job(c,src,n,compressed,9,0));
    }
    free(src);free(out);free(compressed);free(c);
    puts("PASS 128 raw deflate joins, varied lengths, encodings, and undersized destinations");
}
