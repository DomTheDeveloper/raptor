// Include the adapter in this translation unit to exercise private row code.
#define main av_entry
#include "../raptor/verified/io/av.c"
#undef main
#include <assert.h>
int main(void){
    unsigned seed=3301;
    for(unsigned n=1;n<=8192;n++){
        U *p=malloc(n),*wanted=malloc(n);
        assert(p&&wanted);
        U v=0;
        for(unsigned i=0;i<n;i++){
            seed=seed*1664525u+1013904223u;
            p[i]=seed>>24;
            wanted[i]=v=(U)(v+p[i]);
        }
        unfilter_sub(p,n);assert(!memcmp(p,wanted,n));
        free(wanted);free(p);
    }
    puts("PASS PNG Sub prefix sums at all 8192 supported widths");
}
