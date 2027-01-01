// Compare the private member path with the public level-one encoder.
#include "../raptor/verified/io/level1.h"
#include "../raptor/verified/io/contract.h"
#include "../raptor/verified/io/member_encoder.h"
#include <assert.h>
#include <stdio.h>
static unsigned state=192937;
static unsigned random_word(void){
    state=state*1664525u+1013904223u;
    return state>>8;
}
int main(void){
    MemberCoder *c=member_new();
    struct libdeflate_compressor *ref=libdeflate_alloc_compressor(1);
    assert(c&&ref);
    unsigned sizes[]={131072,131074,196608,262144,262146,327680,524286,524288};
    unsigned count=0;
    for(unsigned trial=0;trial<160;trial++){
        unsigned n=trial<80?sizes[trial/10]:131072+2*(random_word()%196609);
        unsigned period=random_word()%32768+1;
        U *in=malloc(n);
        size_t bound=member_bound(c,n),cap=libdeflate_gzip_compress_bound(ref,n);
        U *out=malloc(bound),*expect=malloc(cap);
        assert(in&&out&&expect);
        for(unsigned i=0;i<n;i++){
            unsigned v=random_word();
            switch(trial%10){
            case 0:in[i]=v;break;
            case 1:in[i]=0;break;
            case 2:in[i]=i%239;break;
            case 3:in[i]=i<period?v:in[i-period];break;
            case 4:in[i]=v&15;break;
            case 5:in[i]=i<65535?0:v;break;
            case 6:in[i]=(i/17+i/53)&255;break;
            case 7:in[i]=i<32768||i%32768==0?v:in[i-32767];break;
            case 8:in[i]=i%99<32?42:v;break;
            default:in[i]=v&3;break;
            }
        }
        size_t a=member_encode(c,in,n,out,bound);
        size_t b=libdeflate_gzip_compress(ref,in,n,expect,cap);
        if(!a||!b||a!=b||memcmp(out,expect,a)){
            fprintf(stderr,"mismatch trial %u n=%u %zu vs %zu\n",trial,n,a,b);
            return 1;
        }
        assert(!member_encode(c,in,n,out,23));
        free(in);free(out);free(expect);count++;
    }
    member_free(c);
    libdeflate_free_compressor(ref);
    printf("PASS %u byte-identical level-one members and short destination checks\n",count);
}
