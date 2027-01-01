#include <assert.h>
#include <sys/mman.h>
#include <unistd.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned char U;
extern long raptor_kernel(U*,U*,U*,U*,long);
static U *edge(int n){
    long page=sysconf(_SC_PAGESIZE);
    long size=((n+page-1)/page+1)*page;
    U*p=mmap(0,size,PROT_READ|PROT_WRITE,MAP_ANONYMOUS|MAP_PRIVATE,-1,0);
    assert(p!=MAP_FAILED);assert(mprotect(p+size-page,page,PROT_NONE)==0);
    return p+size-page-n;
}
int main(void){
    unsigned long checked=0;
    for(int trial=1;trial<=260;trial++){
        int n=trial<257?trial:trial==257?65536:trial==258?262143:trial==259?262144:8191;
        U *a=edge(n),*b=edge(n),*l=edge(n),*h=edge(n);
        for(int i=0;i<n;i++){a[i]=i/256;b[i]=i;l[i]=43;h[i]=91;}
        assert(raptor_kernel(a,b,l,h,n)==0);
        for(int i=0;i<n;i++){
            unsigned x=i/256%256,y=i%256,low=x<y?x:y,high=x>y?x:y;
            assert(a[i]==x&&b[i]==y&&l[i]==(3*low+high+3)/4&&h[i]==(low+3*high+3)/4);checked++;
        }
        assert(raptor_kernel(a,a,l,h,n)==0);
        assert(!memcmp(a,l,n)&&!memcmp(a,h,n));
        assert(raptor_kernel(a,b,l,l,n)!=0);
        if(n>1)assert(raptor_kernel(a,b,l,a+1,n)!=0);
        assert(raptor_kernel(0,b,l,h,n)!=0);
        assert(raptor_kernel(a,b,l,h,-1)!=0);
        assert(raptor_kernel(a,b,l,h,0)!=0);
        assert(raptor_kernel(a,b,l,h,262145)!=0);
    }
    printf("passed %lu pairs across 260 guarded lengths plus alias, null and range tests\n",checked);
}
