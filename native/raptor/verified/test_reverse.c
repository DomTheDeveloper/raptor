/* Cross-check the runtime with a scalar definition, including negative
   values, large nonzero multiples of the width and exhaustion exactly on
   the first zero. Compile together with reverse.c using -march=native. */
#include <assert.h>
#include <stdio.h>
#include <limits.h>
long rt_reverse(const long*,long,long,long);

static long reference(const long *p, long length, long mask, long limit) {
    long buf[8]={0};
    for(long i=0;i<length;++i)buf[i]=p[i];
    for(long t=0;t<limit;++t){
        long k=buf[0]&mask;
        if(!k)return t;
        for(long a=0,b=k;a<b;++a,--b) {
            long z=buf[a];buf[a]=buf[b];buf[b]=z;
        }
    }
    return buf[0]==0?limit:-1;
}
static unsigned long rnd(void){
    static unsigned long v=0x6e5054e8910ull;
    v^=v<<13;v^=v>>7;v^=v<<17;return v;
}
int main(void) {
    int tests=0;
    for (long width=1;width<=8;width*=2) {
        for (long len=0;len<=width;++len) {
            for(int trial=0;trial<2000;++trial) {
                long p[8];
                for (int i=0;i<8;i++) {
                    static const long special[]={LONG_MIN,LONG_MAX,0,1,-1,8,16,-8,256,512};
                    unsigned long x=rnd();
                    p[i]=trial%3==0?special[x%10]:trial%3==1?(long)x:(long)(x%width);
                }
                long cap=(long)(rnd()%89);
                assert(rt_reverse(p,len,width-1,cap)==reference(p,len,width-1,cap));
                ++tests;
            }
        }
    }
    long nonzero[]={1,256};
    assert(rt_reverse(nonzero,2,7,1)==-1);
    assert(rt_reverse(nonzero,2,7,2)==1);
    assert(rt_reverse(nonzero,1,7,1)==1);
    printf("PASS %d signed and padded reversal chains and 3 zero-boundary checks\n",tests);
}
