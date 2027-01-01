// Link the exact private RAPTOR loop and its corresponding manual C loop
// into one test process. Both calls use the very same two buffer addresses.
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef unsigned char U;
typedef long (*Kernel)(U*,U*,long);
extern long native_loop(U*,U*,long);
extern long manual_loop(U*,U*,long);

static uint64_t clock_ns(clockid_t id){
    struct timespec t;
    if(clock_gettime(id,&t))abort();
    return (uint64_t)t.tv_sec*1000000000ull+t.tv_nsec;
}

static unsigned state=9107;
static unsigned rnd(void){
    state^=state<<13;
    state^=state>>17;
    state^=state<<5;
    return state;
}

int main(int argc,char **argv){
    if(argc!=4)return 2;
    long n=strtol(argv[2],NULL,10);
    if(n<=0||n>262144)return 2;
    int row=atoi(argv[3]);
    _Alignas(64) static U x[262208],y[262208],start[524288],want[524288];
    Kernel functions[2]={native_loop,manual_loop};
    const int iterations=(32*1024*1024)/n;
    // First compare a single call, before repeated in-place transforms.
    for(int trial=-3;trial<40;trial++){
        for(long i=0;i<2*n;i++)start[i]=(U)rnd();
        unsigned offset=row?(unsigned)(trial+3)%64:0;
        U *a=x+offset,*b=y+offset;
        long expected=0;
        for(int position=0;position<2;position++){
            int index=position^((trial+2)&1);
            Kernel f=functions[index];
            memcpy(a,start,n);memcpy(b,start+n,n);
            long check=0;
            uint64_t wall=clock_ns(CLOCK_MONOTONIC);
            uint64_t cpu=clock_ns(CLOCK_THREAD_CPUTIME_ID);
            for(int j=0;j<(trial==-3?1:iterations);j++){
                long z=f(a,b,n);
                if(z<0)return 3;
                check+=z;
            }
            cpu=clock_ns(CLOCK_THREAD_CPUTIME_ID)-cpu;
            wall=clock_ns(CLOCK_MONOTONIC)-wall;
#ifdef PRIOR_REVERSED
            // This symmetric transform was stored in reverse order by
            // the prior gzip compiler. Normalize only outside the timer.
            if(index){U *t=a;a=b;b=t;}
#endif
            if(!position){
                memcpy(want,a,n);memcpy(want+n,b,n);
                expected=check;
            }else if(check!=expected||memcmp(a,want,n)||memcmp(b,want+n,n))return 4;
#ifdef PRIOR_REVERSED
            if(index){U *t=a;a=b;b=t;}
#endif
            if(trial>=0)printf("%s,%ld,%d,%d,%s,%d,%llu,%llu\n",argv[1],n,trial,position,
                index?"c":"raptor",iterations,(unsigned long long)wall,(unsigned long long)cpu);
        }
    }
    return 0;
}
