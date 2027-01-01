typedef unsigned char Byte;
static inline int overlap(Byte *x,Byte *y,unsigned long n){
    return (unsigned long)x-(unsigned long)y+n-1<2*n-1;
}
static inline int valid(Byte*a,Byte*b,Byte*l,Byte*h,long n){
    return (unsigned long)n-1<262144 && a&&b&&l&&h&&
     !overlap(a,l,n)&&!overlap(b,l,n)&&!overlap(a,h,n)&&!overlap(b,h,n)&&!overlap(l,h,n);
}
#ifdef PRIOR
long raptor_kernel(Byte *a,Byte *b,Byte *l,Byte *h,long n){
    return valid(a,b,l,h,n)?fn_feature(a,b,l,h,n):1;
}
#endif
