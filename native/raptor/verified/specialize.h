#pragma once
// Compile the library-facing driver and the checked transform together.
// The generated source contains only fixed tokens and decimal constants.
// In particular, neither the source function name nor SQL becomes C syntax.
inline string specializedUnit(const Pipeline& f,const Plan& p){
    const auto& s=f.schedule;
    bool fold=p.mode==Plan::Fold;
    need(fold||p.mode==Plan::InPlace,"expected pipeline transform");
    need(f.adapter=="sql"||f.adapter=="av"||f.adapter=="gz"||
         f.adapter=="gzword"||f.adapter=="fastgz"||f.adapter=="members","unknown driver");
    ostringstream out;
    // Only the private decoder has an explicit fast-loop slack contract.
    // The strict level-one matcher must preserve zlib's first mismatch.
    if((s.policy&RP_RELEASE)&&(f.adapter=="fastgz"||f.adapter=="members"))
        out<<"#define RP_WIDE_COPY 1\n";
    if(f.adapter=="gzword"&&(s.policy&RP_TOKENS))out<<"#define RP_WIDE_MATCH 1\n";
    // Inlining the level-one encoder increases text size. Keep this trial
    // opt-in until there is a repeatable end-to-end gain over the shared library.
    const char *encoder=getenv("RAPTOR_MEMBER_ENCODER");
    if(encoder&&!strcmp(encoder,"1")&&f.adapter=="members"&&s.second==1&&
       s.first>=65536&&s.first<=262144)
        out<<"#define RP_MEMBER_ENCODER 1\n";
    if(f.adapter=="fastgz"&&(s.policy&RP_JOIN))out<<"#define RP_DRAIN 1\n";
    out<<"#define _GNU_SOURCE\n#include \"contract.h\"\n#include <immintrin.h>\n"
       <<"const struct Schedule raptor_schedule={"<<s.first<<","<<s.second<<","
       <<s.tile<<","<<s.reverse<<",{";
    for(unsigned char c:s.query){out<<unsigned(c)<<",";if(!c)break;}
    out<<"},"<<s.policy<<"};\n";
    // Same node order as the standalone emitter. Use unaligned accesses,
    // since columns and slices into a rolling tile can start at any byte.
    static const char* op[]={"min_epu8","max_epu8","avg_epu8","adds_epu8","subs_epu8",
                             "and_si512","or_si512","xor_si512","add_epi8","sub_epi8"};
    auto transform=[&](bool tail){
        const char* load=tail?"_mm512_maskz_loadu_epi8(mask,":"_mm512_loadu_si512(";
        out<<"__m512i v0="<<load<<"a+i), v1="<<load<<"b+i);\n";
        int dst=2;
        for(auto [k,a,b]:p.nodes){
            need(k>=0&&k<10&&a>=0&&b>=0&&a<dst&&b<dst&&dst<8,"instruction range");
            out<<"__m512i v"<<dst++<<"=_mm512_"<<op[k]<<"(v"<<a<<",v"<<b<<");\n";
        }
        for(int r:p.result)need(r>=0&&r<dst,"result range");
        if(fold){
            out<<"sum=_mm512_add_epi64(sum,_mm512_sad_epu8(v"<<p.result[0]<<",v"<<p.result[1]<<"));\n";
        }else{
            for(int lane=0;lane<2;lane++)
                out<<(tail?"_mm512_mask_storeu_epi8(":"_mm512_storeu_si512(")
                   <<(lane?"b":"a")<<"+i,"<<(tail?"mask,":"")<<"v"<<p.result[lane]<<");\n";
        }
    };
    out<<"static inline __attribute__((always_inline)) long rp_apply(U*a,U*b,long n){\n"
       <<"if(!a||!b||(unsigned long)n-1>=262144)return -1;\n";
    if(fold){
        need(optimal::candidate(p.programs[0],0)==optimal::candidate(p.programs[1],0),"non-neutral tail");
        out<<"__m512i sum=_mm512_setzero_si512();\n";
    }else{
        out<<"if((uintptr_t)a-(uintptr_t)b+n-1<2*(uintptr_t)n-1)return -1;\n";
    }
    // GCC can remove the tail at a constant call site. Keep a guarded
    // remainder for short final tiles, odd-width images and dynamic rows.
    out<<"long i=0;\n#pragma GCC unroll "<<(fold||p.vectorStep==256?4:2)<<"\n"
       <<"for(;i+64<=n;i+=64){\n";
    transform(false);
    out<<"}\nif(i<n){__mmask64 mask=(1ULL<<(n-i))-1;\n";
    transform(true);
    out<<"}\nreturn "<<(fold?"_mm512_reduce_add_epi64(sum)":"0")<<";}\n"
       <<"#define "<<(fold?"raptor_fold":"raptor_inplace")<<" rp_apply\n"
       <<"#include \""<<(f.adapter=="gzword"?"strict":f.adapter)<<".c\"\n";
    return out.str();
}
