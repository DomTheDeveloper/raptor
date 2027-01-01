#define _GNU_SOURCE
#include <sys/mman.h>
#include <unistd.h>
#include <assert.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
typedef unsigned char U;
long raptor_inplace(U*,U*,long);
enum { CAP=262144 };
static U* guarded(void){
    long ps=sysconf(_SC_PAGESIZE);
    assert(ps>0&&!(CAP%ps));
    U *m=mmap(NULL,CAP+2*ps,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(m!=MAP_FAILED&&mprotect(m+ps,CAP,PROT_READ|PROT_WRITE)==0);
    return m+ps;
}
int main(int argc,char**argv){
    assert(argc==2);
    int step=atoi(argv[1]);
    assert(step==1||step==64||step==128||step==256);
    U *A=guarded(),*B=guarded();
    long lens[]={1,2,63,64,65,127,128,129,191,192,193,255,256,257,3840,16384,65536,65537,131072,261120,262016,262080,262143,CAP};
    for(int m=0;m<3;m++){
        for(size_t k=0;k<sizeof(lens)/sizeof(*lens);k++){
            long n=lens[k];if(m==2&&n==CAP)continue;
            U *a=A+(m==0?0:m==1?CAP-n:1),*b=B+(m==0?0:m==1?CAP-n:1);
            for(long i=0;i<n;i++){a[i]=i/256;b[i]=i;}
            assert(raptor_inplace(a,b,n)==((n%step)?-1:0));
            for(long i=0;i<n;i++){
                unsigned x=(i/256)&255,y=i&255,h=x>y?x:y,l=x>y?y:x;
                assert(a[i]==(n%step?x:(3*h+l+3)/4));
                assert(b[i]==(n%step?y:(h+3*l+3)/4));
            }
        }
    }
    assert(raptor_inplace(NULL,B,128)==-1&&raptor_inplace(A,NULL,128)==-1);
    assert(raptor_inplace(A,A+1,128)==-1&&raptor_inplace(A+1,A,128)==-1);
    assert(raptor_inplace(A,B,0)==-1&&raptor_inplace(A,B,CAP+128)==-1);
    printf("PASS step %d including both guard edges, unaligned spans, divisibility, output and errors\n",step);
}
