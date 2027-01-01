/* Linux x86-64, LP64. The caller owns argv for the duration of the call.
 * rt_parse returns an error number or zero. All output functions return a
 * process exit status, including rt_error, which reports to standard error. */
#ifndef RAPTOR_SMALL_RT_H
#define RAPTOR_SMALL_RT_H
// Preconditions from the checked parameter ranges: 0 <= lo,hi <= capacity,
// 1 <= m <= key capacity. Read no byte beyond the logical input length.
static inline long rt_literal(const unsigned char *p,long lo,long hi,const unsigned char *key,long m){
    const long limit=hi-m+1;
    long i=lo;
#if defined(__AVX2__)
    typedef char lanes __attribute__((vector_size(32)));
    lanes zero={0}, first=zero+(char)key[0], last=zero+(char)key[m-1];
    // A candidate must match at both ends. Each bit denotes one legal
    // starting index. Low bits are consumed first to preserve source order.
    for(;i+32<=limit;i+=32){
        lanes a,b;
        __builtin_memcpy(&a,p+i,32);
        __builtin_memcpy(&b,p+i+m-1,32);
        unsigned bits=(unsigned)__builtin_ia32_pmovmskb256((lanes)((a==first)&(b==last)));
        while(bits){
            long off=i+__builtin_ctz(bits);
            long j=1;
            while(j<m-1 && p[off+j]==key[j])++j;
            if(j>=m-1)return off;
            bits &= bits-1;
        }
    }
#endif
    for(;i<limit;++i){
        if(p[i]!=key[0])continue;
        long j=1;
        while(j<m && p[i+j]==key[j])++j;
        if(j==m)return i;
    }
    return hi;
}
static inline long rt_next_edge(const unsigned char *p,long lo,long hi,unsigned char key){
    long k=rt_literal(p,lo,hi,&key,1);
    return k<hi?k+1:hi;
}
static inline long rt_prev_edge(const unsigned char *p,long lo,long hi,unsigned char key){
#if defined(__AVX2__)
    typedef char lanes __attribute__((vector_size(32)));
    lanes zero={0}, target=zero+(char)key;
    while(hi-lo>=32){
        hi-=32;
        lanes chunk;
        __builtin_memcpy(&chunk,p+hi,32);
        unsigned hits=(unsigned)__builtin_ia32_pmovmskb256((lanes)(chunk==target));
        if(hits)return hi+32-__builtin_clz(hits);
    }
#endif
    while(hi>lo && p[hi-1]!=key)--hi;
    return hi;
}
static inline long rt_push_bytes(const unsigned char *p,long lo,long hi,unsigned char *out,long w,long cap){
    if(hi<=lo)return w;
    long size=hi-lo;
    long n=size>cap-w?cap-w:size;
    const unsigned char *s=p+lo;
    unsigned char *d=out+w;
    // For overlapping forward copies the source loop may read its own writes.
    // Only use bulk moves on disjoint spans. Fixed-width copies need no libc.
    if((unsigned long)d-(unsigned long)s>=(unsigned long)n &&
       (unsigned long)s-(unsigned long)d>=(unsigned long)n && n>=8){
        long i=0;
        while(i+16<=n){__builtin_memcpy(d+i,s+i,16);i+=16;}
        if(i+8<=n)__builtin_memcpy(d+i,s+i,8);
        if(i<n)__builtin_memcpy(d+n-8,s+n-8,8);
    }else for(long j=0;j<n;++j)d[j]=s[j];
    return size>n?-1:w+n;
}
// Preconditions: both spans contain n bytes, n is a checked nonnegative
// length. 255 - x == x xor 255 for each unsigned byte. Overlapping buffers
// must retain the original ascending-store order, including exact aliases.
static inline void rt_reverse_bytes(const unsigned char *src,unsigned char *dst,
                                    long n,unsigned char mask){
    long i=0;
#if defined(__AVX2__)
    if((unsigned long)src-(unsigned long)dst >= (unsigned long)n &&
       (unsigned long)dst-(unsigned long)src >= (unsigned long)n){
#if defined(__AVX512VBMI__) && defined(__AVX512BW__)
        typedef unsigned char bytes __attribute__((vector_size(64)));
        const bytes order={63,62,61,60,59,58,57,56,55,54,53,52,51,50,49,48,
                           47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,
                           31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,
                           15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0};
#else
        typedef unsigned char bytes __attribute__((vector_size(32)));
        const bytes order={31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,
                           15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0};
#endif
        const long width=sizeof(bytes);
        for(;i+width<=n;i+=width){
            bytes x;
            __builtin_memcpy(&x,src+n-i-width,width);
            x=__builtin_shuffle(x,order)^mask;
            __builtin_memcpy(dst+i,&x,width);
        }
    }
#endif
    for(;i<n;i++)dst[i]=src[n-1-i]^mask;
}

// Sum three interleaved unsigned bytes per value. For each group of
// three consecutive vectors the phase rotates, then starts again at zero.
static inline long rt_sum_le24(const unsigned char *src,long n){
    long i=0,a=0,b=0,c=0;
#if defined(__AVX2__)
#if defined(__AVX512BW__)
    typedef char chunk __attribute__((vector_size(64)));
    typedef long long sums __attribute__((vector_size(64)));
    #define RAPTOR_SAD __builtin_ia32_psadbw512
#else
    typedef char chunk __attribute__((vector_size(32)));
    typedef long long sums __attribute__((vector_size(32)));
    #define RAPTOR_SAD __builtin_ia32_psadbw256
#endif
    const long w=sizeof(chunk);
    const chunk zero={0};
    const chunk masks[3]={
        {-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0
#if defined(__AVX512BW__)
        ,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1
#endif
        },
        {0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1
#if defined(__AVX512BW__)
        ,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0
#endif
        },
        {0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0
#if defined(__AVX512BW__)
        ,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0
#endif
        }
    };
    sums va={0},vb={0},vc={0};
    for(;i+w<=n;i+=w){
        #pragma GCC unroll 3
        for(int k=0;k<3;k++){
            chunk v;
            __builtin_memcpy(&v,src+3*i+k*w,w);
            const int z=(3-(k*w)%3)%3;
            va+=RAPTOR_SAD(v&masks[z],zero);
            vb+=RAPTOR_SAD(v&masks[(z+1)%3],zero);
            vc+=RAPTOR_SAD(v&masks[(z+2)%3],zero);
        }
    }
    for(int k=0;k<w/8;k++){a+=va[k];b+=vb[k];c+=vc[k];}
    #undef RAPTOR_SAD
#endif
    for(;i<n;i++){a+=src[3*i];b+=src[3*i+1];c+=src[3*i+2];}
    return a+256*b+65536*c;
}

// The accumulator can never exceed the checked array capacity.
static inline long rt_byte_tally(const unsigned char *p,long n,unsigned char target){
    long i=0, total=0;
#if defined(__AVX2__) && defined(__POPCNT__)
    typedef char vec __attribute__((vector_size(32)));
    const vec zero={0},key=zero+(char)target;
    for(;i+32<=n;i+=32){
        vec x;
        __builtin_memcpy(&x,p+i,32);
        unsigned mask=(unsigned)__builtin_ia32_pmovmskb256((vec)(x==key));
        total+=__builtin_popcount(mask);
    }
#endif
    while(i<n)total+=p[i++]==target;
    return total;
}
// Private bit streams. The checked caller proves bit+width <= capacity.
// These byte loads never cross the end, including partial final fields.
static inline unsigned long rp_get(const unsigned char *p,long bit,int width){
    unsigned long x=0;
    for(int j=0;j<width;){
        int off=bit%8;
        int k=width-j<8-off?width-j:8-off;
        x|=(unsigned long)((p[bit/8]>>off)&((1u<<k)-1))<<j;
        bit+=k;j+=k;
    }
    return x;
}
static inline void rp_put(unsigned char *p,long bit,int width,unsigned long v){
    while(width){
        int off=bit%8;
        int k=width<8-off?width:8-off;
        unsigned mask=((1u<<k)-1)<<off;
        p[bit/8]=(unsigned char)((p[bit/8]&~mask)|(((unsigned)v<<off)&mask));
        v>>=k;bit+=k;width-=k;
    }
}
// Sum complete words by bit plane, including a scalar tail.
static inline long rp_lane_sum(const unsigned char *p,long n,int width){
    const long lanes=64/width;
    const unsigned long ones=~0UL/((1UL<<width)-1);
    long sum=0, j=0;
    for(;j+lanes<=n;j+=lanes){
        unsigned long v;
        __builtin_memcpy(&v,p+(j*width)/8,8);
        for(int k=0;k<width;k++){
            unsigned long x=(v>>k)&ones;
#if defined(__POPCNT__)
            sum+=(long)__builtin_popcountl(x)<<k;
#else
            x-=((x>>1)&0x5555555555555555UL);
            x=(x&0x3333333333333333UL)+((x>>2)&0x3333333333333333UL);
            x=(x+(x>>4))&0x0f0f0f0f0f0f0f0fUL;
            sum+=(long)((x*0x0101010101010101UL)>>56)<<k;
#endif
        }
    }
    for(;j<n;j++)sum+=(p[(j*width)/8]>>((j*width)%8))&((1UL<<width)-1);
    return sum;
}

// Optimal byte lane operations. The generated function uses the scalar
// operations for a non-vector target, overlap and the final partial vector.
static inline int rpobulk(const unsigned char *a,const unsigned char *b,long n){
    unsigned long x=(unsigned long)a,y=(unsigned long)b;
    return x==y || (x>y?x-y:y-x)>=(unsigned long)n;
}
static inline unsigned char rpos0(int a,int b){return a<b?a:b;}
static inline unsigned char rpos1(int a,int b){return a>b?a:b;}
static inline unsigned char rpos2(int a,int b){return (a+b+1)/2;}
static inline unsigned char rpos3(int a,int b){return a+b>255?255:a+b;}
static inline unsigned char rpos4(int a,int b){return a>b?a-b:0;}
#if defined(__AVX512BW__)
#define RPOLANES 64
typedef unsigned char rpovec __attribute__((vector_size(64)));
typedef char rpoarg __attribute__((vector_size(64)));
static inline rpovec rpov0(rpovec a,rpovec b){return (rpovec)__builtin_ia32_pminub512_mask((rpoarg)a,(rpoarg)b,(rpoarg){0},~0ULL);}
static inline rpovec rpov1(rpovec a,rpovec b){return (rpovec)__builtin_ia32_pmaxub512_mask((rpoarg)a,(rpoarg)b,(rpoarg){0},~0ULL);}
static inline rpovec rpov2(rpovec a,rpovec b){return (rpovec)__builtin_ia32_pavgb512_mask((rpoarg)a,(rpoarg)b,(rpoarg){0},~0ULL);}
static inline rpovec rpov3(rpovec a,rpovec b){return (rpovec)__builtin_ia32_paddusb512_mask((rpoarg)a,(rpoarg)b,(rpoarg){0},~0ULL);}
static inline rpovec rpov4(rpovec a,rpovec b){return (rpovec)__builtin_ia32_psubusb512_mask((rpoarg)a,(rpoarg)b,(rpoarg){0},~0ULL);}
#elif defined(__AVX2__)
#define RPOLANES 32
typedef unsigned char rpovec __attribute__((vector_size(32)));
typedef char rpoarg __attribute__((vector_size(32)));
static inline rpovec rpov0(rpovec a,rpovec b){return (rpovec)__builtin_ia32_pminub256((rpoarg)a,(rpoarg)b);}
static inline rpovec rpov1(rpovec a,rpovec b){return (rpovec)__builtin_ia32_pmaxub256((rpoarg)a,(rpoarg)b);}
static inline rpovec rpov2(rpovec a,rpovec b){return (rpovec)__builtin_ia32_pavgb256((rpoarg)a,(rpoarg)b);}
static inline rpovec rpov3(rpovec a,rpovec b){return (rpovec)__builtin_ia32_paddusb256((rpoarg)a,(rpoarg)b);}
static inline rpovec rpov4(rpovec a,rpovec b){return (rpovec)__builtin_ia32_psubusb256((rpoarg)a,(rpoarg)b);}
#else
#define RPOLANES 1
typedef unsigned char rpovec;
#define rpov0 rpos0
#define rpov1 rpos1
#define rpov2 rpos2
#define rpov3 rpos3
#define rpov4 rpos4
#endif
int rt_parse(const char *s, long *out);
int rt_error(int code);
__attribute__((pure)) long rt_len(const char *s);
int rt_print(long x);
int rt_line(const char *s, long n);
int rt_fact(const char *s);
int rt_fold(const char *s, const char *offset, long threshold, int degree);
#endif
