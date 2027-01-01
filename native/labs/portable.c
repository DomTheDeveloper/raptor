// Portable adapter test only. Preserve the output order of labs/manual.c.
#include "../raptor/verified/io/contract.h"
const struct Schedule raptor_schedule={262144,1,APP==4?262144:65536,APP==3,"",APP==3?RP_TOKENS:RP_BATCH|(APP==5?(RP_JOIN|RP_RELEASE):RP_RELEASE)};
long raptor_inplace(U *a,U *b,long n){
    if(!a||!b||n<=0||n>262144)return -1;
    for(long i=0;i<n;i++){
        unsigned x=a[i],y=b[i],mid=(x+y+1)/2;
        U lo=((x<y?x:y)+mid+1)/2;
        U hi=((x>y?x:y)+mid+1)/2;
        a[i]=APP==3?hi:lo;
        b[i]=APP==3?lo:hi;
    }
    return 0;
}
