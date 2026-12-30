#define SHORT 1
#define LONG 2
#include "types.h"
#include <immintrin.h>
extern unsigned fresh_fire(const Graph*,unsigned,unsigned,uint8_t*);
#ifndef MAXGAPS
#define MAXGAPS 3
#endif
#ifndef FASTUNIQUE
#define FASTUNIQUE 0
#endif
#ifndef WIDE
#define WIDE 0
#endif
#define INL static inline __attribute__((always_inline))
INL unsigned word(const Row *r){unsigned x;memcpy(&x,r->edge,4);return x;}
INL __m128i odds(const Row *r,unsigned w,unsigned v){
    return _mm_setr_epi32(word(r+w),word(r+3*w),word(r+5*w),v==8?word(r+7*w):0);
}
INL unsigned hit(unsigned x,unsigned target){
    unsigned y=x^(target*0x01010101u);
    return (y-0x01010101u)&0x80808080u;
}
INL unsigned rank(const Row*r,unsigned t){
    unsigned x=hit(word(r),t);return x&-x;
}
INL unsigned choose(const Row*r,unsigned s,unsigned w,int side,unsigned opts){
    while(opts&(opts-1)){
        unsigned y=__builtin_ctz(opts),u=s+y*w;
        if(rank(r+u,u+side)<rank(r+u,u+w))return y;
        opts&=opts-1;
    }
    return __builtin_ctz(opts);
}
INL unsigned gaps(__m128i d,unsigned w){
    unsigned u=_mm_testn_epi32_mask(_mm_cmpeq_epi8(d,_mm_set1_epi8(-w)),_mm_set1_epi8(-1));
    unsigned v=_mm_testn_epi32_mask(_mm_cmpeq_epi8(d,_mm_set1_epi8(w)),_mm_set1_epi8(-1));
    return _pdep_u32(u,0x55)|_pdep_u32(v,0xaa);
}
INL unsigned span(unsigned side,unsigned low,unsigned high,unsigned mask){
    unsigned below=side&-low;
    unsigned end=below^(below-1u);
    unsigned prior=side&(low-1u);
    unsigned begin=prior?(2u<<(31-__builtin_clz(prior))):1u;
    unsigned candidates=mask&end&-begin;
    unsigned a=candidates&((low<<1)-1u),b=candidates&-high;
    return a && b?a|(b<<16):0;
}
INL unsigned check(const Graph*g,unsigned s,unsigned t,uint8_t *out,unsigned w,unsigned v){
    const Row *r=g->row+s;
    __m128i base=_mm_set1_epi8(s);
    __m128i centers=_mm_add_epi8(base,_mm_setr_epi32(w*0x01010101,3*w*0x01010101,5*w*0x01010101,7*w*0x01010101));
    __m128i c=odds(r,w,v);
    __m128i d=_mm_sub_epi8(c,centers);
    __m128i path=_mm_add_epi8(base,_mm_setr_epi8(-7*w,-6*w,-5*w,-4*w,-3*w,-2*w,-w,0,w,2*w,3*w,4*w,5*w,6*w,7*w,8*w));
    if(v==6)path=_mm_sub_epi8(path,_mm_set1_epi8(2*w));
    unsigned missing=gaps(d,w)&((1u<<v)-1);
    unsigned low=missing&-missing, high=2u<<(31-__builtin_clz(missing));
    __m128i left=_mm_sub_epi8(odds(r-(s!=0),w,v),_mm_sub_epi8(centers,_mm_set1_epi8(1)));
    __m128i right=_mm_sub_epi8(odds(r+1,w,v),_mm_add_epi8(centers,_mm_set1_epi8(1)));
    __m256i both=_mm256_set_m128i(right,left);
    __m256i u=_mm256_cmpeq_epi8(both,_mm256_set1_epi8(-w));
    __m256i z=_mm256_cmpeq_epi8(both,_mm256_set1_epi8(w));
    unsigned up=_mm256_testn_epi32_mask(u,u),dn=_mm256_testn_epi32_mask(z,z);
    unsigned pair=_pdep_u32(up,0x5555)|_pdep_u32(dn,0xaaaa);
    unsigned gl=(uint8_t)pair,gr=pair>>8;
    unsigned need=high-low;
    if((gl&need)&&(gr&need))return fresh_fire(g,s,t,out);
    __m128i evens=_mm_setr_epi32(word(r),word(r+2*w),word(r+4*w),v==8?word(r+6*w):0);
    __m128i ee=_mm_sub_epi8(evens,_mm_sub_epi8(centers,_mm_set1_epi8(w)));
    __m256i edges=_mm256_set_m128i(_mm_unpackhi_epi32(ee,d),_mm_unpacklo_epi32(ee,d));
    unsigned l=_mm256_test_epi32_mask(_mm256_cmpeq_epi8(edges,_mm256_set1_epi8(-1)),_mm256_set1_epi8(-1));
    unsigned p=_mm256_test_epi32_mask(_mm256_cmpeq_epi8(edges,_mm256_set1_epi8(1)),_mm256_set1_epi8(-1));
    l=(l&((1u<<v)-1))|((!!hit(word(g->row+t),t-1))<<v);
    p=(p&((1u<<v)-1))|((!!hit(word(g->row+t),t+1))<<v);
    unsigned L=0,R=0;
    if(!(gl&need))L=span(gl,low,high,l);
    if(!(gr&need))R=span(gr,low,high,p);
    if(!(L|R))return fresh_fire(g,s,t,out);
    unsigned a,b; int side;
    if(L&&R){
        unsigned x=choose(g->row,s,w,-1,(uint16_t)L),y=choose(g->row,s,w,1,(uint16_t)R);
        unsigned u=s+(x<y?x:y)*w;
        if(rank(g->row+u,u+(x<=y?-1:w))<rank(g->row+u,u+(y<=x?1:w))){a=x;side=-1;}else{a=y;side=1;}
    }else{
        side=L?-1:1;a=choose(g->row,s,w,side,(uint16_t)(L|R));
    }
    b=choose(g->row,s+side,w,-side,(side<0?L:R)>>16);
    __m128i id=_mm_setr_epi8(-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10);
    if(v==6)id=_mm_sub_epi8(id,_mm_set1_epi8(2));
    path=_mm_add_epi8(path,_mm_set1_epi8(2*w));
    path=_mm_sub_epi8(path,_mm_and_si128(_mm_cmpgt_epi8(id,_mm_set1_epi8(a)),_mm_set1_epi8(w-side)));
    path=_mm_sub_epi8(path,_mm_and_si128(_mm_cmpgt_epi8(id,_mm_set1_epi8(b+1)),_mm_set1_epi8(w+side)));
    _mm_storeu_si128((__m128i*)(out+112),path);
    return v+3;
}
static __attribute__((noinline)) unsigned step9(const Graph*g,unsigned s,unsigned t,uint8_t *out){return check(g,s,t,out,9,6);}
static __attribute__((noinline)) unsigned step11(const Graph*g,unsigned s,unsigned t,uint8_t *out){return check(g,s,t,out,11,8);}
static __attribute__((noinline)) unsigned step13(const Graph*g,unsigned s,unsigned t,uint8_t *out){return check(g,s,t,out,13,8);}
__attribute__((noinline,aligned(64)))
unsigned fury(const Graph*restrict g,unsigned s,unsigned t,uint8_t*restrict out,uint8_t *scratch,unsigned width){
    if((width==11) & (s<11) & (t==s+88)){
        __m128i packed=_mm_setr_epi32(word(g->row+s+11),word(g->row+s+33),word(g->row+s+55),word(g->row+s+77));
        __m128i base=_mm_set1_epi8((char)s);
        __m128i delta=_mm_sub_epi8(packed,_mm_add_epi8(base,_mm_setr_epi32(168430090u,538976288u,909522486u,1280068684u)));
        unsigned mask=_mm_test_epi8_mask(delta,_mm_set1_epi8(4)) & 65535u;
        unsigned nv=__builtin_popcount(mask);
        if(nv==8){
            __m128i path=_mm_add_epi8(base,_mm_setr_epi8(0,0,0,0,0,0,0,0,11,22,33,44,55,66,77,88));
            _mm_storeu_si128((__m128i*)(out+112),path);
            return 9;
        }
        if(nv+LONG>=8)return step11(g,s,t,out);
        return fresh_fire(g,s,t, out);
    }
    if((width==9) & (s<9) & (t==s+54)){
        __m128i packed=_mm_setr_epi32(word(g->row+s+9),word(g->row+s+27),word(g->row+s+45),0);
        __m128i base=_mm_set1_epi8((char)s);
        __m128i delta=_mm_sub_epi8(packed,_mm_add_epi8(base,_mm_setr_epi32(134744072u,437918234u,741092396u,4294967295u)));
        unsigned mask=_mm_test_epi8_mask(delta,_mm_set1_epi8(8)) & 4095u;
        unsigned nv=__builtin_popcount(mask);
        if(nv==6){
            __m128i path=_mm_add_epi8(base,_mm_setr_epi8(0,0,0,0,0,0,0,0,0,0,9,18,27,36,45,54));
            _mm_storeu_si128((__m128i*)(out+112),path);
            return 7;
        }
        if(nv+SHORT>=6)return step9(g,s,t,out);
        return fresh_fire(g,s,t, out);
    }
    if((width==13) & (s<13) & (t==s+104)){
        __m128i packed=_mm_setr_epi32(word(g->row+s+13),word(g->row+s+39),word(g->row+s+65),word(g->row+s+91));
        __m128i base=_mm_set1_epi8((char)s);
        __m128i delta=_mm_sub_epi8(packed,_mm_add_epi8(base,_mm_setr_epi32(202116108u,640034342u,1077952576u,1515870810u)));
        unsigned mask=_mm_test_epi8_mask(delta,_mm_set1_epi8(4)) & 65535u;
        unsigned nv=__builtin_popcount(mask);
        if(nv==8){
            __m128i path=_mm_add_epi8(base,_mm_setr_epi8(0,0,0,0,0,0,0,0,13,26,39,52,65,78,91,104));
            _mm_storeu_si128((__m128i*)(out+112),path);
            return 9;
        }
        if(nv+LONG>=8)return step13(g,s,t,out);
        return fresh_fire(g,s,t, out);
    }
    return fresh_fire(g,s,t,out);
}
