#include "adapter.h"
typedef char V __attribute__((vector_size(64)));
#define AVG(a,b) __builtin_ia32_pavgb512_mask(a,b,(V){0},~0ULL)
#define MINB(a,b) __builtin_ia32_pminub512_mask(a,b,(V){0},~0ULL)
#define MAXB(a,b) __builtin_ia32_pmaxub512_mask(a,b,(V){0},~0ULL)
static inline void pair(V a,V b,V *l,V *h){
    V middle=AVG(a,b);
#if defined(APP) && (defined(WIRE_ORDER) || APP==5 || (APP==4 && !defined(PRIOR_MEMBERS)))
    V *t=l;l=h;h=t;
#endif
#ifdef UNORDERED_SUM
    // PSADBW consumes the absolute difference. Either lane order works.
    *l=AVG(a,middle);
    *h=AVG(b,middle);
#else
    *l=AVG(MINB(a,b),middle);
    *h=AVG(MAXB(a,b),middle);
#endif
}
typedef unsigned long long Q __attribute__((vector_size(64)));
#ifdef FOLD
long raptor_fold(Byte*a,Byte*b,long n){
#else
long raptor_inplace(Byte*a,Byte*b,long n){
#endif
    if(!a||!b||(unsigned long)n-1>=262144)return -1;
#ifdef FOLD
    Q sum={0};
#else
    if(overlap(a,b,n))return -1;
#endif
#if defined(PAIR128) && !defined(FOLD)
    // The three matched fixed-width drivers only call on multiples of 128.
    if(n%128)return -1;
    for(long i=0;i<n;i+=128){
        #pragma GCC unroll 2
        for(long offset=0;offset<128;offset+=64){
            V x,y,l,h;
            __builtin_memcpy(&x,a+i+offset,64);__builtin_memcpy(&y,b+i+offset,64);
            pair(x,y,&l,&h);
            __builtin_memcpy(a+i+offset,&h,64);__builtin_memcpy(b+i+offset,&l,64);
        }
    }
    return 0;
#else
    long i=0;
#ifdef UNORDERED_SUM
    #pragma GCC unroll 4
#endif
    for(;i+64<=n;i+=64){
        V x,y,l,h;
        __builtin_memcpy(&x,a+i,64);__builtin_memcpy(&y,b+i,64);
        pair(x,y,&l,&h);
#ifdef FOLD
        sum+=(Q)__builtin_ia32_psadbw512(h,l);
#else
        __builtin_memcpy(a+i,&h,64);__builtin_memcpy(b+i,&l,64);
#endif
    }
    if(i<n){
        unsigned long long mask=(1ULL<<(n-i))-1;
        V x=__builtin_ia32_loaddquqi512_mask((char*)a+i,(V){0},mask);
        V y=__builtin_ia32_loaddquqi512_mask((char*)b+i,(V){0},mask);
        V l,h;pair(x,y,&l,&h);
#ifdef FOLD
        sum+=(Q)__builtin_ia32_psadbw512(h,l);
#else
        __builtin_ia32_storedquqi512_mask((char*)a+i,h,mask);
        __builtin_ia32_storedquqi512_mask((char*)b+i,l,mask);
#endif
    }
#ifdef FOLD
    return (sum[0]+sum[4]+(sum[2]+sum[6]))+(sum[1]+sum[5]+(sum[3]+sum[7]));
#else
    return 0;
#endif
#endif
}
