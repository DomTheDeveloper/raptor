#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#include <sys/mman.h>
#include <limits.h>
#include <stdlib.h>
typedef unsigned char U;
long raptor_inplace(U*,U*,long);
long raptor_fold(U*,U*,long);
static size_t page;
static U *area(void){
    U *base=mmap(NULL,262144+page*2,PROT_READ|PROT_WRITE,MAP_ANONYMOUS|MAP_PRIVATE,-1,0);
    assert(base!=MAP_FAILED);
    assert(!mprotect(base,page,PROT_NONE)&&!mprotect(base+page+262144,page,PROT_NONE));
    return base+page;
}
int main(void){
    page=sysconf(_SC_PAGESIZE);assert(262144%page==0);
    U*A=area(),*B=area(),*X=area(),*Y=area();
    for(int i=0;i<262144;i++){X[i]=i/256;Y[i]=i;}
    long total=0;
    for(int mode=0;mode<2;mode++)for(int trial=1;trial<=265;trial++){
        int extra[]={257,511,513,8191,16384,32768,65536,262143,262144};
        long n=trial<=256?trial:extra[trial-257];
        U *a=A+(mode?262144-n:0),*b=B+(mode?262144-n:0);
        memcpy(a,X,n);memcpy(b,Y,n);
        long expected=0;
        for(int i=0;i<n;i++){
            int x=X[i],y=Y[i],l=x<y?x:y,h=x>y?x:y;
            expected+=(3*h+l+3)/4-(h+3*l+3)/4;
        }
        assert(raptor_fold(a,b,n)==expected);
        assert(raptor_fold(b,a,n)==expected&&raptor_fold(a,a,n)==0);
        assert(raptor_inplace(a,a,n)==-1);
        if(n>1){
            assert(raptor_inplace(A,A+1,n)==-1);
            assert(raptor_inplace(A+1,A,n)==-1);
        }
        assert(!memcmp(a,X,n)&&!memcmp(b,Y,n));
        assert(raptor_inplace(a,b,n)==0);
        for(int i=0;i<n;i++){
            int x=X[i],y=Y[i],l=x<y?x:y,h=x>y?x:y;
            assert(a[i]==(3*h+l+3)/4&&b[i]==(h+3*l+3)/4);
        }
        total+=n;
    }
    long invalid[]={LONG_MIN,-1,0,262145,LONG_MAX};
    for(int i=0;i<5;i++){
        assert(raptor_inplace(A,B,invalid[i])==-1);
        assert(raptor_fold(A,B,invalid[i])==-1);
    }
    assert(raptor_inplace(NULL,B,128)==-1&&raptor_inplace(A,NULL,128)==-1);
    assert(raptor_fold(NULL,B,128)==-1&&raptor_fold(A,NULL,128)==-1);
    memset(A,0,262144);memset(B,255,262144);
    assert(raptor_fold(A,B,262144)==128L*262144);
    assert(raptor_inplace(A,A+65536,65536)==0);
    printf("PASS %ld positions, 530 guard configurations, bounds, null, aliases, sum and output bytes\n",total);
}
