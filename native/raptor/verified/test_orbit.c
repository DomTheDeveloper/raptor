/* cc -O3 -march=native orbit.c test_orbit.c -o /tmp/test-orbit */
#include <stdio.h>
#include <limits.h>

long rt_orbit(const long *,const long *,long,unsigned,long);
static unsigned long state = 873952715UL;
static unsigned long word(void) {
    state ^= state >> 19;
    state ^= state << 13;
    state ^= state >> 23;
    return state;
}

static long reference(const long *x,const long *y,long steps,unsigned shift,long limit) {
    long d=1L<<shift, bits=0;
    for(int i=0;i<8;i++){
        unsigned long a=0,b=0;
        int bit=1;
        for(long j=0;j<steps;j++){
            long r=(long)(a*a-b*b),s=(long)(2*a*b);
            a=(unsigned long)(r/d)+(unsigned long)x[i];
            b=(unsigned long)(s/d)+(unsigned long)y[i];
            if((long)(a*a+b*b)>limit){bit=0;break;}
        }
        bits=2*bits+bit;
    }
    return bits;
}

int main(void) {
    long x[8],y[8];
    for(int i=0;i<40000;i++){
        unsigned shift=i%63;
        long steps=(long)(word()%101)-1;
        long limit=i%3==0?LONG_MAX:(long)word();
        for(int k=0;k<8;k++){
            x[k]=(long)word();y[k]=(long)word();
            if(i%4==1) {x[k]%=5000000;y[k]%=5000000;}
        }
        if(i%4==1){shift=20;limit=4L<<40;}
        long a=rt_orbit(x,y,steps,shift,limit);
        long b=reference(x,y,steps,shift,limit);
        if(a!=b){
            fprintf(stderr,"trial %d, shift %u, %ld vs %ld\n",i,shift,a,b);
            return 1;
        }
    }
    puts("PASS 40000 signed, fixed-point, variable scaling and full-width orbit batches");
    return 0;
}
