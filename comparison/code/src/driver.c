/* Linux x86-64. No C library, hidden allocator, decimal library or VM. */
#include "abi.h"
#define B 1000000000u
#define COLD __attribute__((noinline))
_Static_assert(sizeof(Row)==32 && sizeof(Value)==16 && sizeof(size_t)==8,"ABI");
#if RAPTOR
#include "kernel.h"
#endif
static inline long sys3(long nr,long a,long b,long c) {
    __asm__ volatile("syscall":"+a"(nr):"D"(a),"S"(b),"d"(c):"rcx","r11","memory","cc");
    return nr;
}
static COLD void *reserve(size_t bytes) {
    register long flags __asm__("r10")=0x22; /* MAP_PRIVATE|MAP_ANONYMOUS */
    register long fd __asm__("r8")=-1;
    register long off __asm__("r9")=0;
    long p=9;
    __asm__ volatile("syscall":"+a"(p):"D"(0L),"S"(bytes),"d"(3L),"r"(flags),"r"(fd),"r"(off):"rcx","r11","memory","cc");
    return p<=0 ? NULL : (void*)p;
}
static COLD int send_bytes(int fd,const char *p,size_t bytes) {
    while(bytes){
        long wrote=sys3(1,fd,(long)p,bytes);
        if(wrote<=0)return 0;
        p+=wrote; bytes-=(size_t)wrote;
    }
    return 1;
}
#define FAIL(msg) do{send_bytes(2,msg "\n",sizeof(msg)); return 2;}while(0)
typedef struct { const char* start; size_t digits; int negative; } Token;
typedef struct {size_t n,S,M,K,longest;} Shape;
static inline int parse(const char **at,const char *end,Token *x) {
    const char *p=*at;
    if(p==end)return 0;
    x->negative=*p=='-';
    p+=(*p=='+' || *p=='-');
    x->start=p;
    while(p<end && (unsigned)(*p-'0')<10u)++p;
    x->digits=(size_t)(p-x->start); *at=p;
    return x->digits!=0;
}
static inline int next(const char**p,const char*end,Token*a,Token*b) {
    if(!parse(p,end,a)||*p==end||*(*p)++!=',')return 0;
    if(!parse(p,end,b))return 0;
    if(*p<end&&**p=='\r')++*p;
    if(*p==end||*(*p)++!='\n')return 0;
#if REVERSE
    Token x=*a; *a=*b; *b=x;
#endif
#if SIGN_MODE & 1
    a->negative=0;
#endif
#if SIGN_MODE & 2
    b->negative=0;
#endif
#if SIGN_MODE & 4
    a->negative=!a->negative;
#endif
    return 1;
}
static inline size_t span(Token x){return (x.digits+8)/9;}
static COLD int count_rows(const char*p,const char*end,Shape*shape){
    size_t n=0,total=0,biggest=0,K=0,longest=0;
    while(p<end){
        Token a,b;
        if(!next(&p,end,&a,&b))return 0;
        if(a.digits+b.digits>K)K=a.digits+b.digits;
        if(a.digits>longest)longest=a.digits;
        if(b.digits>longest)longest=b.digits;
        size_t k=span(a)+span(b);
        total+=k; if(k>biggest)biggest=k;
        ++n;
    }
    *shape=(Shape){n,total,biggest,K,longest}; return 1;
}
static inline int64_t read_int(Token x,uint32_t*dst){
    size_t n=0,r=x.digits;
    while(r){
        size_t l=r>9?r-9:0;
        uint32_t v=0;
        for(size_t i=l;i<r;++i)v=10*v+(unsigned)(x.start[i]-'0');
        dst[n++]=v; r=l;
    }
    while(n && !dst[n-1])--n;
    return x.negative?-(int64_t)n:(int64_t)n;
}
static COLD int fill(const char*p,const char*end,Shape h,void*mem){
#if COMPACT
    Value *out=(Value*)mem;
    uint32_t *pool=(uint32_t*)(out+h.n), *in=pool+h.S;
#else
    Row *rows=(Row*)mem;
    Value *out=(Value*)(rows+h.n);
    uint32_t *in=(uint32_t*)(out+h.n), *pool=in+h.S;
#endif
    for(size_t i=0;i<h.n;i++){
        Token a,b;
        if(!next(&p,end,&a,&b))return 0;
        size_t k=span(a),cap=k+span(b);
        int64_t na=read_int(a,in),nb=read_int(b,in+k);
        out[i]=(Value){pool,0};
#if COMPACT
        make_line(in,na,in+k,nb,&out[i]);
#else
        rows[i]=(Row){in,in+k,na,nb};
        in+=cap;
#endif
        pool+=cap;
    }
    return p==end;
}
/* The input mapping is no longer live here. Emit backward into that storage. */
static COLD int print_total(Value x,char*buf,size_t count) {
    char*end=buf+count,*p=end;
    *--p='\n';
    size_t n=x.len<0?(size_t)-x.len:(size_t)x.len;
    if(!n)*--p='0';
    for(size_t i=0;i<n;i++){
        uint32_t d=x.d[i];
        for(unsigned j=0;j<9;j++){
            if(p==buf)return 0;
            *--p=(char)('0'+d%10); d/=10;
            if(i+1==n&&!d)break;
        }
    }
    if(x.len<0){if(p==buf)return 0;*--p='-';}
    return send_bytes(1,p,(size_t)(end-p));
}
#if COMPACT
static inline int64_t small(Token x){
    int64_t v=0;
    for(size_t i=0;i<x.digits;i++)v=v*10+(x.start[i]-'0');
    return x.negative?-v:v;
}
static COLD int packed(const char*p,const char*end,size_t n,size_t w,void *mem,Value*ans){
    for(size_t i=0;i<n;++i){
        Token a,b;
        if(!next(&p,end,&a,&b))return 0;
        int64_t v=small(a)*small(b);
        if(w==1)((int8_t*)mem)[i]=(int8_t)v;
        else if(w==2)((int16_t*)mem)[i]=(int16_t)v;
        else if(w==4)((int32_t*)mem)[i]=(int32_t)v;
        else ((int64_t*)mem)[i]=v;
    }
    int64_t result=w==1?add8(mem,n):w==2?add16(mem,n):w==4?add32(mem,n):add64(mem,n);
    size_t count=0;uint64_t u=magnitude(result);
    while(u){ans->d[count++]=(uint32_t)(u%B);u/=B;}
    ans->len=signed_len(count,result<0);return 1;
}
#endif
int entry(const uintptr_t *sp){
    if(sp[0]!=2 && sp[0]!=3)FAIL("ArityError");
    size_t budget=SIZE_MAX;
    if(sp[0]==3){
        const char *q=(const char*)sp[3];budget=0;
        if(!*q)FAIL("BudgetFormatError");
        while(*q){
            unsigned digit=(unsigned)(*q++-'0');
            if(digit>=10||budget>(SIZE_MAX-digit)/10)FAIL("BudgetFormatError");
            budget=budget*10+digit;
        }
    }
    long fd=sys3(2,sp[2],0,0);
    if(fd<0)FAIL("FileOpenError");
    long length=sys3(8,fd,0,2);
    if(length<0||sys3(8,fd,0,0)!=0)FAIL("FileSeekError");
    if(length>INT64_MAX-2)FAIL("AddressSpaceError");
    size_t f=(size_t)length;
    if(f+2>budget)FAIL("MemoryBudgetError");
    char *buf=reserve(f+2);
    if(!buf)FAIL("AllocationError");
    for(size_t done=0;done<f;){
        long r=sys3(0,fd,(long)(buf+done),f-done);
        if(r<=0)FAIL("FileReadError");
        done+=(size_t)r;
    }
    sys3(3,fd,0,0);
    if(!f)return print_total((Value){NULL,0},buf,f+2)?0:3;
    char *end=buf+f;
    if(end[-1]!='\n'){ if(end[-1]=='\r')FAIL("NumberFormatError"); *end++='\n'; }
    Shape h;
    if(!count_rows(buf,end,&h))FAIL("NumberFormatError");
    typedef unsigned __int128 U;
#if COMPACT
    size_t width=packed_width(h.n,h.K,h.longest);
    U bytes=width?(U)width*h.n:(U)16*h.n+(U)4*h.S+(U)4*h.M;
#else
    U bytes=(U)48*h.n+(U)8*h.S;
#endif
    if(bytes>INT64_MAX)FAIL("AddressSpaceError");
    if(bytes>budget-f-2)FAIL("MemoryBudgetError");
    void*mem=reserve((size_t)bytes);
    if(!mem)FAIL("AllocationError");
#if COMPACT
    uint32_t small_answer[3];Value answer={small_answer,0};Value *out=&answer;
    if(width){
        if(!packed(buf,end,h.n,width,mem,out))FAIL("ShapeError");
    }else{
        if(!fill(buf,end,h,mem))FAIL("ShapeError");
        out=(Value*)mem;
        fold(out,h.n);
    }
#else
    if(!fill(buf,end,h,mem))FAIL("ShapeError");
    Row *rows=(Row*)mem;
    Value *out=(Value*)(rows+h.n);
    compute(rows,out,h.n);
#endif
    int ok=print_total(out[0],buf,f+2);
    sys3(11,(long)mem,(long)bytes,0);
    sys3(11,(long)buf,f+2,0);
    return ok?0:3;
}
