/* Exact base-10^9 backend. Values own adjacent regions in a single array.
 * No restrict on merge operands. The left sum may reuse a consumed prefix
 * of the right region after comparison. */
static inline size_t magnitude(int64_t x){return x<0?(size_t)-x:(size_t)x;}
static inline int64_t signed_len(size_t n,int negative){return negative?-(int64_t)n:(int64_t)n;}
typedef unsigned __int128 Wide;
#if defined(__AVX2__)
#include <immintrin.h>
#endif
static COLD Wide chunks(const uint32_t*x,const uint32_t*y,size_t k,size_t count){
    Wide sum=0;
        for(size_t i=0;i<count;i+=8){
#if defined(__AVX2__)
            __m256i lhs=_mm256_loadu_si256((const __m256i*)(x+i));
            __m256i rhs=_mm256_loadu_si256((const __m256i*)(y+(k-i-7)));
            rhs=_mm256_permutevar8x32_epi32(rhs,_mm256_setr_epi32(7,6,5,4,3,2,1,0));
            __m256i pair=_mm256_add_epi64(_mm256_mul_epu32(lhs,rhs),
                _mm256_mul_epu32(_mm256_srli_epi64(lhs,32),_mm256_srli_epi64(rhs,32)));
            __m128i halves=_mm_add_epi64(_mm256_castsi256_si128(pair),_mm256_extracti128_si256(pair,1));
            uint64_t t=(uint64_t)_mm_cvtsi128_si64(_mm_add_epi64(halves,_mm_srli_si128(halves,8)));
#else
            uint64_t t=0;
            for(unsigned j=0;j<8;++j)t+=(uint64_t)x[i+j]*y[k-i-j];
#endif
            sum+=t;
        }
    return sum;
}
static COLD size_t multiply(uint32_t *z,const uint32_t *x,size_t a,const uint32_t *y,size_t b) {
    /* Column convolution. A block of eight products is below 8*10^18.
     * All terms of one diagonal plus carry fit in 128 bits on this ABI.
     * One division per output limb instead of one per pair. */
    Wide carry=0;
    for(size_t k=0;k<a+b-1;++k){
        size_t i=k>=b?k-b+1:0,stop=k<a?k+1:a;
        Wide sum=carry;
        if(stop-i>=8){
            size_t count=(stop-i)&~(size_t)7;
            sum+=chunks(x+i,y,k-i,count); i+=count;
        }
        for(;i<stop;i++)sum+=(uint64_t)x[i]*y[k-i];
        uint64_t hi=sum>>64,lo=(uint64_t)sum,q,rem,top=hi/B;
        /* Divide only after reducing the high half below B. */
        hi-=top*B;
        __asm__("divq %4":"=a"(q),"=d"(rem):"a"(lo),"d"(hi),"r"((uint64_t)B):"cc");
        z[k]=(uint32_t)rem;carry=((Wide)top<<64)|q;
    }
    z[a+b-1]=(uint32_t)carry;
    return a+b-(carry==0);
}
static inline void make_line(const uint32_t*x,int64_t na,const uint32_t*y,int64_t nb,Value *v) {
    size_t a=magnitude(na),b=magnitude(nb),size=0;
    if(a && b){
        if(a==1 && b==1){
            uint64_t t=(uint64_t)x[0]*y[0];
            v->d[0]=(uint32_t)(t%B);v->d[1]=(uint32_t)(t/B);size=1+(t>=B);
        }else size=multiply(v->d,x,a,y,b);
    }
    v->len=signed_len(size,(na<0)!=(nb<0));
}
static COLD void combine(Value *left, Value *right){
    uint32_t *z=left->d,*x=z,*y=right->d;
    int64_t l=left->len,r=right->len;
    size_t a=magnitude(l),b=magnitude(r);
    if(!b)return;
    if(a<=2 && b<=2){
        int64_t u=(a?x[0]:0)+(a>1?(int64_t)x[1]*B:0);
        int64_t v=y[0]+(b>1?(int64_t)y[1]*B:0);
        int64_t w=(l<0?-u:u)+(r<0?-v:v);
        uint64_t m=magnitude(w);
        z[0]=(uint32_t)(m%B);
        size_t len=m?1:0;
        if(m>=B){m/=B;z[1]=(uint32_t)(m%B);len=2;if(m>=B){z[2]=1;++len;}}
        left->len=signed_len(len,w<0);return;
    }
    int subtract=(l<0)!=(r<0),neg=l<0;
    int swap=a<b;
    if(subtract && a==b){
        size_t end=a;
        while(end && x[end-1]==y[end-1])--end;
        if(!end){left->len=0;return;}
        swap=x[end-1]<y[end-1];
    }
    if(swap){size_t t=a;a=b;b=t;x=right->d;y=z;neg=r<0;}
    uint32_t carry=0;
    if(subtract){
        for(size_t i=0;i<a;i++){
            uint32_t lhs=x[i],rhs=carry+(i<b?y[i]:0);
            carry=lhs<rhs;
            z[i]=lhs+B*carry-rhs;
        }
        while(a && !z[a-1])--a;
    }else{
        for(size_t i=0;i<a;i++){
            uint32_t w=x[i]+carry+(i<b?y[i]:0);
            carry=w>=B;z[i]=w-carry*B;
        }
        if(carry)z[a++]=1;
    }
    left->len=signed_len(a,neg);
}
static COLD void fold(Value *v,size_t n){
    if(n==1)return;
    size_t k=n/2;
    fold(v,k);fold(v+k,n-k);combine(v,v+k);
}
#if !COMPACT
void compute(const Row *rows,Value *out,size_t n){
    for(size_t i=0;i<n;++i)make_line(rows[i].a,rows[i].na,rows[i].b,rows[i].nb,out+i);
    fold(out,n);
}
#else
/* A batch can qualify for a checked narrow representation from digit counts
 * alone. The accumulator stays exact through every node by triangle inequality. */
static inline size_t packed_width(size_t n,size_t k,size_t longest){
    if(!n||longest>9)return 0;
    size_t p=1;
    for(size_t i=0;i<k;i++)p*=10;
    if(n>INT64_MAX/p)return 0;
    return k<=2?1:k<=4?2:k<=9?4:8;
}
#define REDUCE(T,NAME) \
static COLD int64_t NAME(const T *v,size_t n){ \
    if(n<=8){int64_t s=0;for(size_t i=0;i<n;i++)s+=(int64_t)v[i];return s;} \
    size_t k=n/2;return NAME(v,k)+NAME(v+k,n-k); \
}
REDUCE(int8_t,add8)
REDUCE(int16_t,add16)
REDUCE(int32_t,add32)
REDUCE(int64_t,add64)
#endif
