// Narrow decimal records accumulate in registers. Every row outside the
// proven digit envelope, including records split across input chunks, is
// parsed by the original full-precision decoder. No speculative load crosses
// the final line feed in the current chunk.
using Acc = __int128;
[[maybe_unused]] static Big exact_acc(Acc x) {
    if (x >= INT64_MIN && x <= INT64_MAX) return Big(static_cast<long>(x));
    Big v;
    __uint128_t magnitude = x < 0 ? __uint128_t(-x) : __uint128_t(x);
    mpz_import(v.get_mpz_t(),1,1,sizeof magnitude,0,0,&magnitude);
    return x < 0 ? -v : v;
}
static bool slow_row(Batch& b,std::string_view s,bool lf) {
    if(lf && !s.empty() && s.back()=='\r') s.remove_suffix(1);
    auto i=s.find(',');
    return i!=s.npos && b.append(s.substr(0,i),s.substr(i+1));
}
static bool narrow_chunk(Batch& b,const char* it,const char* end) {
    // Every row needs at least four bytes. One row per byte is conservative.
    [[maybe_unused]] Acc sumq=0,sump=0,sumprod=0;
    unsigned count=0;
    while(it!=end) {
        const char* start=it;
        auto slow=[&] {
            const char* next=start;
            while(*next!='\n') ++next;
            it=next+1;
            return slow_row(b,std::string_view(start,next-start),true);
        };
        bool neg=*it=='-';
        it+=neg || *it=='+';
        const char* digits=it;
        long q=0;
        while(unsigned(*it-'0')<10 && it-digits<@Q@) q=q*10+(*it++-'0');
        if(it==digits || *it!=',') {
            if(!slow()) return false;
            continue;
        }
        if(neg) q=-q;
        ++it;
        neg=*it=='-';
        it+=neg || *it=='+';
        digits=it;
        int64_t small=0;
        while(unsigned(*it-'0')<10 && it-digits<18) small=small*10+(*it++-'0');
        Acc p=small;
        if(unsigned(*it-'0')<10){
            do {p=p*10+(*it++-'0');} while(unsigned(*it-'0')<10 && it-digits<@P@);
        }
        if(it==digits || *it!='\n') {
            if(!slow()) return false;
            continue;
        }
        ++it;
        if(neg) p=-p;
        ++count;
        sumq+=q;
        sump+=p;
        sumprod+=p*q;
    }
    b.direct+=count;
    @MERGE@
    return true;
}
static bool fused_decode(Batch& b,std::istream& input) {
    std::array<char,@BYTES@> buffer;
    std::string spill;
    while(input) {
        input.read(buffer.data(),buffer.size());
        auto n=input.gcount();
        if(n==0) break;
        const char* begin=buffer.data();
        const char* end=begin+n;
        const char* split=end;
        while(split!=begin && split[-1]!='\n') --split;
        if(split==begin) {spill.append(begin,n);continue;}
        if(!spill.empty()) {
            const char* line=begin;
            while(*line!='\n') ++line;
            spill.append(begin,line-begin);
            if(!slow_row(b,spill,true))return false;
            spill.clear();
            begin=line+1;
        }
        if(!narrow_chunk(b,begin,split)) return false;
        spill.append(split,end-split);
    }
    return spill.empty() || slow_row(b,spill,false);
}
