// Exercise the private two-vector reduction all the way up to guard pages.
#define _GNU_SOURCE
#include <sys/mman.h>
#include <unistd.h>
#include <assert.h>
#include <stdio.h>
#include "../raptor/verified/io/contract.h"
enum { CAP=262144 };
static U *guarded(void){
    long page=sysconf(_SC_PAGESIZE);
    assert(page>0&&CAP%page==0);
    U *p=mmap(NULL,CAP+2*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(p!=MAP_FAILED&&!mprotect(p+page,CAP,PROT_READ|PROT_WRITE));
    return p+page;
}
int main(void){
    U *a=guarded(),*b=guarded();
    for(unsigned i=0;i<CAP;i++){
        a[i]=(U)(i>>8);b[i]=(U)i;
    }
    assert(!mprotect(a,CAP,PROT_READ)&&!mprotect(b,CAP,PROT_READ));
    long expected=0;
    for(unsigned n=1;n<=CAP;n++){
        unsigned k=CAP-n,x=a[k],y=b[k],hi=x>y?x:y,lo=x>y?y:x;
        expected+=(3*hi+lo+3)/4-(hi+3*lo+3)/4;
        if(n<=512||n%4096<2||n%4096==4095||n>CAP-256)
            assert(raptor_fold(a+k,b+k,n)==expected);
    }
    assert(raptor_fold(a,a,CAP)==0);
    assert(raptor_fold(a,b,0)==-1&&raptor_fold(a,b,CAP+1)==-1);
    assert(raptor_fold(NULL,b,32)==-1&&raptor_fold(a,NULL,256)==-1);
    puts("PASS read-only reduction, 256 tail residues, guard edges and all byte pairs");
}
