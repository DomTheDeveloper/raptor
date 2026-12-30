#include <immintrin.h>
_Static_assert(sizeof(Row)==8 && offsetof(Row,degree)==4, "row layout");
typedef __m512i V;
#define MI _mm512_min_epu8
#define SEL _mm512_mask_blend_epi8
#define LT _mm512_cmplt_epu8_mask
#define PER _mm512_permutexvar_epi8
#define S _mm512_set1_epi8
#define IDX _mm512_setr_epi32(0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30)
#define INL static inline __attribute__((always_inline))
typedef struct{V a,b,c,d;} Edges;
INL V pair(V a,V b){return _mm512_permutex2var_epi32(a,IDX,b);}
/* Only read initialized rows. Lanes 126/127 must stay unreachable. */
INL V read8(const Graph*g,const unsigned char *p,unsigned index){
    unsigned n=g->size;
    if(index+8<=63) return _mm512_loadu_si512(p);
    __mmask8 m=n>=index+8?255:n<=index?0:(1u<<(n-index))-1;
    return _mm512_maskz_loadu_epi64(m,p);
}
INL Edges load64(const Graph*g,int off){
    const unsigned char *p=(const unsigned char*)g+8*off;
    V r[4];
    for(int i=0;i<4;i++){
        V x=pair(read8(g,p+128*i,off+16*i),read8(g,p+128*i+64,off+16*i+8));
        V row=_mm512_add_epi8(S(off+16*i),_mm512_setr_epi32(0,16843009,33686018,50529027,67372036,84215045,101058054,117901063,134744072,151587081,168430090,185273099,202116108,218959117,235802126,252645135));
        r[i]=SEL(_mm512_cmpeq_epi8_mask(x,row),x,S(127));
        if(off==64 && i==3) r[i]=_mm512_mask_mov_epi8(r[i],0xfffffffffff00000ull,S(127));
    }
    return (Edges){r[0],r[1],r[2],r[3]};
}
INL Edges transpose(Edges x,Edges y,int offset){
   V l=pair(x.a,x.b),m=pair(x.c,x.d),n=pair(y.a,y.b),p=pair(y.c,y.d);
   if(offset){
        V idx=_mm512_add_epi32(IDX,_mm512_set1_epi32(1));
        l=_mm512_permutex2var_epi32(x.a,idx,x.b);
        m=_mm512_permutex2var_epi32(x.c,idx,x.d);
        n=_mm512_permutex2var_epi32(y.a,idx,y.b);
        p=_mm512_permutex2var_epi32(y.c,idx,y.d);
   }
   // Unpack edge ids via word then byte deinterleaving.
   V idx0=_mm512_setr_epi32(0x00020000,0x00060004,0x000a0008,0x000e000c,0x00120010,0x00160014,0x001a0018,0x001e001c,0x00220020,0x00260024,0x002a0028,0x002e002c,0x00320030,0x00360034,0x003a0038,0x003e003c);
   V idx1=_mm512_add_epi16(idx0,_mm512_set1_epi16(1));
   V lm=_mm512_permutex2var_epi16(l,idx0,m),lm1=_mm512_permutex2var_epi16(l,idx1,m);
   V np=_mm512_permutex2var_epi16(n,idx0,p),np1=_mm512_permutex2var_epi16(n,idx1,p);
   V i=_mm512_setr_epi32(0x06040200,0x0e0c0a08,0x16141210,0x1e1c1a18,0x26242220,0x2e2c2a28,0x36343230,0x3e3c3a38,0x46444240,0x4e4c4a48,0x56545250,0x5e5c5a58,0x66646260,0x6e6c6a68,0x76747270,0x7e7c7a78);
   V j=_mm512_add_epi8(i,S(1));
   return (Edges){_mm512_permutex2var_epi8(lm,i,np),_mm512_permutex2var_epi8(lm,j,np),_mm512_permutex2var_epi8(lm1,i,np1),_mm512_permutex2var_epi8(lm1,j,np1)};
}
/* Odd width means every real edge flips id parity. Permutes index
   the opposite parity vector by (v>>1)&63. The high bits are ignored. */
INL Edges shift(Edges e){return (Edges){_mm512_srli_epi16(e.a,1),_mm512_srli_epi16(e.b,1),_mm512_srli_epi16(e.c,1),_mm512_srli_epi16(e.d,1)};}
INL V relax(V v,Edges i,V old){
    V m=_mm512_ternarylogic_epi32(PER(i.a,v),PER(i.b,v),PER(i.c,v),0xfe);
    return _mm512_ternarylogic_epi32(m,PER(i.d,v),old,0xfe);
}
INL V parent(V v,Edges e,Edges i){
    V a=PER(i.a,v),b=PER(i.b,v),c=PER(i.c,v),d=PER(i.d,v);
    V p=SEL(LT(b,a),e.a,e.b),q=SEL(LT(d,c),e.c,e.d);
    return SEL(LT(MI(c,d),MI(a,b)),p,q);
}
static __attribute__((noinline)) unsigned grid_wave(const Graph*g,unsigned s,unsigned t,uint8_t *out){
    if(s==t){out[127]=s;return 1;}
    Edges low=load64(g,0),hi=load64(g,64);
    Edges E=transpose(low,hi,0),O=transpose(low,hi,1);
    Edges e=shift(E),o=shift(O);
    __mmask64 target=1ull<<(t/2);
    V odd=_mm512_maskz_set1_epi8(t&1?target:0,-1);
    V even=_mm512_maskz_set1_epi8(t&1?0:target,-1);
    __mmask64 source=1ull<<(s/2);
    unsigned k=0;
    /* Within either parity an earlier arrival decrements its unsigned
       label more often. The initial odd goal gets a separate minimum. */
    V oe=S(-1),oo=S(-1);
    for(;;k++){
        even=relax(odd,e,even);
        oe=_mm512_add_epi8(oe,even);
        odd=relax(even,o,odd);
        oo=_mm512_add_epi8(oo,odd);
        if(_mm512_movepi8_mask((s%2?odd:even))&source)break;
        if(k>=60)return 0;
    }
    even=oe;odd=_mm512_mask_mov_epi8(oo,t&1?target:0,S(0));
    unsigned len=2*k+1+(s&1)+(t&1);
    V pe=parent(odd,E,e),po=parent(even,O,o);
    /* Strict comparisons preserve the first minimum at equal distance.
       Emit pairs of successors by binary lifting in-register. */
    V first=s&1?po:pe;
    V second=PER(_mm512_srli_epi16(first,1),s&1?pe:po);
    V idx=_mm512_setr_epi32(0x03020100,0x07060504,0x0b0a0908,0x0f0e0d0c,0x13121110,0x17161514,0x1b1a1918,0x1f1e1d1c,0x23222120,0x27262524,0x2b2a2928,0x2f2e2d2c,0x33323130,0x37363534,0x3b3a3938,0x3f3e3d3c);
    V cur=S(s);
    for(int d=1;d<64;d*=2){
       cur=_mm512_mask_permutexvar_epi8(cur,_mm512_test_epi8_mask(idx,S(d)),_mm512_srli_epi16(cur,1),second);
       second=PER(_mm512_srli_epi16(second,1),second);
    }
    V after=PER(_mm512_srli_epi16(cur,1),first);
    V a=_mm512_unpacklo_epi8(cur,after),b=_mm512_unpackhi_epi8(cur,after);
    V l=_mm512_permutex2var_epi64(a,_mm512_setr_epi64(0,1,8,9,2,3,10,11),b);
    V h=_mm512_permutex2var_epi64(a,_mm512_setr_epi64(4,5,12,13,6,7,14,15),b);
    _mm512_mask_storeu_epi8(out+128-len,len>=64?~0ull:(1ull<<len)-1,l);
    if(len>64)_mm512_mask_storeu_epi8(out+192-len,(1ull<<(len-64))-1,h);
    return len;
}
#undef MI
#undef SEL
#undef LT
#undef PER
#undef S
#undef IDX
#undef INL
