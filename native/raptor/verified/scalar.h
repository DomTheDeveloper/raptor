/* Freestanding signed integer arithmetic for pure scalar entry points.
 * Inline values keep a signed 128-bit payload. On overflow, signed magnitudes
 * consist of little-endian 32-bit limbs. Only the limb count and sign are
 * significant. Published values are immutable for this single CLI invocation.
 * Arena pages are touched on demand. Stop before exceeding available space. */
#ifndef RAPTOR_SCALAR_H
#define RAPTOR_SCALAR_H
typedef __int128 ws;
typedef unsigned __int128 wu;
typedef unsigned long long wd;
typedef struct {ws s; unsigned *digits,n;} wi;
enum { W_CAP=262144 };
static unsigned w_pool[W_CAP],w_cursor;
static inline void w_reset(void){w_cursor=0;}
static unsigned *w_space(unsigned n){
    if(n>W_CAP-w_cursor)r_limit();
    unsigned *p=w_pool+w_cursor;
    w_cursor+=n;
    __builtin_memset(p,0,4UL*n);
    return p;
}
static inline wi w_small(ws x){return (wi){x,0,0};}
static inline int w_truth(wi x){return x.s!=0;}
static inline int w_sign(wi x){return (x.s>0)-(x.s<0);}
static unsigned w_trim(const unsigned *d,unsigned n){
    while(n&&!d[n-1])--n;
    return n;
}
static wi w_pack(int sign,unsigned *d,unsigned n){
    n=w_trim(d,n);
    if(!n)return w_small(0);
    if(n<=4){
        wu v=0;
        for(unsigned i=n;i;--i)v=(v<<32)|d[i-1];
        if(!(v>>127))return w_small(sign<0?-(ws)v:(ws)v);
        if(sign<0&&v==((wu)1<<127))return w_small(-(ws)(v-1)-1);
    }
    return (wi){sign,d,n};
}
static wi w_limbs(wi x){
    if(x.n||!x.s)return x;
    wu v=x.s<0?0-(wu)x.s:(wu)x.s;
    unsigned *d=w_space(4),n=0;
    while(v){d[n++]=(unsigned)v;v>>=32;}
    return (wi){w_sign(x),d,n};
}
static wi w_digits(const char *s){
    long k=rt_len(s);
    if(k<1||k>9L*W_CAP)r_limit();
    unsigned *d=w_space((unsigned)(k+8)/9),n=0;
    for(;*s;++s){
        wd carry=(unsigned)(*s-'0');
        for(unsigned i=0;i<n;++i){
            wd v=(wd)d[i]*10+carry;
            d[i]=(unsigned)v;carry=v>>32;
        }
        if(carry)d[n++]=(unsigned)carry;
    }
    return w_pack(1,d,n);
}
static int w_magcmp(wi a,wi b){
    if(a.n!=b.n)return a.n>b.n?1:-1;
    for(unsigned i=a.n;i;--i)
        if(a.digits[i-1]!=b.digits[i-1])return a.digits[i-1]>b.digits[i-1]?1:-1;
    return 0;
}
static int w_cmp(wi a,wi b){
    if(!a.n&&!b.n)return (a.s>b.s)-(a.s<b.s);
    int sa=w_sign(a),sb=w_sign(b);
    if(sa!=sb)return sa>sb?1:-1;
    // A promoted magnitude exceeds any inline magnitude of the same sign.
    return sa*(!a.n?-1:!b.n?1:w_magcmp(a,b));
}
/* a >= b, and d may alias a. */
static void w_diff(unsigned *d,wi a,wi b){
    wd borrow=0;
    for(unsigned i=0;i<a.n;++i){
        wd v=(wd)a.digits[i]-(i<b.n?b.digits[i]:0U)-borrow;
        d[i]=(unsigned)v;borrow=v>>63;
    }
}
static wi w_sum(wi x,wi y,int subtract){
    wi a=w_limbs(x),b=w_limbs(y);
    if(subtract)b.s=-b.s;
    if(!a.n)return w_pack((int)b.s,b.digits,b.n);
    if(!b.n)return x;
    if(w_magcmp(a,b)<0){wi t=a;a=b;b=t;}
    unsigned *d=w_space(a.n+1);
    if(a.s!=b.s)w_diff(d,a,b);
    else{
        wd carry=0;
        for(unsigned i=0;i<a.n;++i){
            wd v=(wd)a.digits[i]+(i<b.n?b.digits[i]:0U)+carry;
            d[i]=(unsigned)v;carry=v>>32;
        }
        d[a.n]=(unsigned)carry;
    }
    return w_pack((int)a.s,d,a.n+1);
}
static inline wi w_add(wi x,wi y){
    ws z;
    if(!x.n&&!y.n&&!__builtin_add_overflow(x.s,y.s,&z))return w_small(z);
    return w_sum(x,y,0);
}
static inline wi w_sub(wi x,wi y){
    ws z;
    if(!x.n&&!y.n&&!__builtin_sub_overflow(x.s,y.s,&z))return w_small(z);
    return w_sum(x,y,1);
}
static wi w_mul(wi x,wi y){
    ws z;
    if(!x.n&&!y.n&&!__builtin_mul_overflow(x.s,y.s,&z))return w_small(z);
    if(!x.s||!y.s)return w_small(0);
    wi a=w_limbs(x),b=w_limbs(y);
    unsigned *d=w_space(a.n+b.n);
    for(unsigned i=0;i<a.n;++i){
        wd carry=0;
        for(unsigned j=0;j<b.n;++j){
            /* Each sum is at most (2^32-1)^2 + 2*(2^32-1). */
            wd v=(wd)a.digits[i]*b.digits[j]+d[i+j]+carry;
            d[i+j]=(unsigned)v;carry=v>>32;
        }
        d[i+b.n]=(unsigned)carry;
    }
    return w_pack((int)(a.s*b.s),d,a.n+b.n);
}
static wi w_divrem(wi x,wi y,int remainder){
    if(!y.s)r_stop();
    if(!x.s)return x;
    if(!x.n&&!y.n&&x.s>=(-9223372036854775807L-1L)&&x.s<=9223372036854775807L&&
       y.s>=(-9223372036854775807L-1L)&&y.s<=9223372036854775807L){
        if(y.s==-1)return w_small(remainder?0:-x.s);
        return w_small(remainder?(long)x.s%(long)y.s:(long)x.s/(long)y.s);
    }
    wi a=w_limbs(x),b=w_limbs(y);
    if(w_magcmp(a,b)<0)return remainder?x:w_small(0);
    unsigned *q=remainder?0:w_space(a.n);
    wi r={1,w_space(b.n+1),0};
    // The previous remainder is smaller than b. After a one-bit shift
    // and append it is less than 2*b, so just one subtraction is needed.
    for(unsigned i=a.n;i;--i){
        for(unsigned mask=1U<<31;mask;mask>>=1){
            unsigned carry=(a.digits[i-1]&mask)!=0;
            for(unsigned j=0;j<r.n;++j){
                unsigned limb=r.digits[j];
                r.digits[j]=(limb<<1)|carry;
                carry=limb>>31;
            }
            if(carry)r.digits[r.n++]=carry;
            if(w_magcmp(r,b)>=0){
                w_diff(r.digits,r,b);
                r.n=w_trim(r.digits,r.n);
                if(q)q[i-1]|=mask;
            }
        }
    }
    if(remainder)return w_pack((int)a.s,r.digits,r.n);
    return w_pack((int)(a.s*b.s),q,a.n);
}
static int w_print(wi x){
    if(!x.n&&x.s>=(-9223372036854775807L-1L)&&x.s<=9223372036854775807L)return rt_print((long)x.s);
    wi a=w_limbs(x);
    unsigned *d=w_space(a.n);
    __builtin_memcpy(d,a.digits,4UL*a.n);
    // Each limb contributes fewer than ten decimal digits, plus one sign.
    unsigned len=10*a.n+1;
    char *end=(char*)w_space((len+3)/4)+len,*p=end;
    unsigned n=a.n;
    while(n){
        wd r=0;
        for(unsigned i=n;i;--i){
            wd v=(r<<32)|d[i-1];
            d[i-1]=(unsigned)(v/1000000000U);
            r=v%1000000000U;
        }
        n=w_trim(d,n);
        unsigned width=n?9:1;
        for(unsigned i=0;i<width||r;++i){
            *--p=(char)('0'+r%10);r/=10;
        }
    }
    if(x.s<0)*--p='-';
    return rt_line(p,(long)(end-p));
}
#endif
