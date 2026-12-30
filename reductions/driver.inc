#include <algorithm>
#include <charconv>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <string>
#include <string_view>
#include <new>
#include <array>

namespace {
constexpr size_t K=4096;
static bool valid(std::string_view x) {
    size_t i=!x.empty() && (x[0]=='-'||x[0]=='+');
    if(i==x.size())return false;
    for(;i<x.size();i++)if(x[i]<'0'||x[i]>'9')return false;
    return true;
}
static bool readword(std::string_view x,int32_t &v) {
    if(x[0]=='+')x.remove_prefix(1);
    auto y=std::from_chars(x.data(),x.data()+x.size(),v);
    return y.ec==std::errc{}&&y.ptr==x.data()+x.size();
}
static Big wide(std::string_view x){
    if(x[0]=='+')x.remove_prefix(1);
    return Big(std::string(x),10);
}
struct Batch{
    std::array<int32_t,USE_Q?K:0> q;
    std::array<int32_t,USE_P?K:0> p;
    long Q=0,P=0;
    size_t n=0,blocks=0,accepted=0,widened=0;
    Big s=0;
    void flush(){
        if(!n)return;
        blocks++;
#if HAS_WORD
        if(admitted(Q,P,n)){
            s+=(long)FAST(q.data(),p.data(),n);
            accepted+=n;
        }else
#endif
        {
            for(size_t i=0;i<n;i++)
                s+=exact(USE_Q?q[i]:0,USE_P?p[i]:0);
            widened+=n;
        }
        Q=P=0;n=0;
    }
    bool append(std::string_view a,std::string_view b){
        // Erasing a numeric column must still preserve malformed-text errors.
        if(!valid(a)||!valid(b))return false;
        int32_t l=0,r=0;
        if((USE_Q&&!readword(a,l))||(USE_P&&!readword(b,r))){
            flush();
            s+=exact(USE_Q?wide(a):Big(0),USE_P?wide(b):Big(0));
            widened++;
            return true;
        }
        if(USE_Q){q[n]=l;Q=std::max(Q,std::abs((long)l));}
        if(USE_P){p[n]=r;P=std::max(P,std::abs((long)r));}
        if(++n==K)flush();
        return true;
    }
};
int run(int argc,char **argv) {
    if(argc<2 || argc>3 || (argc==3 && std::string_view(argv[2])!="--stats")){
        std::cerr<<"ArgumentError\n";return 2;}
    std::ifstream data(argv[1],std::ios::binary);
    if(!data){std::cerr<<"FileOpenError\n";return 2;}
    Batch b;
    std::string line;
    while(std::getline(data,line)){
        if(!line.empty() && line.back()=='\r' && !data.eof())line.pop_back();
        std::string_view row(line);auto i=row.find(',');
        if(i==row.npos||!b.append(row.substr(0,i),row.substr(i+1))){
            std::cerr<<"NumberFormatError\n";return 2;}
    }
    if(data.bad()||!data.eof()){std::cerr<<"FileReadError\n";return 2;}
    b.flush();
    if(argc==3)std::cerr<<"blocks="<<b.blocks<<" word_rows="<<b.accepted<<" gmp_rows="<<b.widened<<"\n";
    std::cout<<b.s<<"\n"<<std::flush;
    return std::cout?0:3;
}
}
static_assert(sizeof(long)==8);
int main(int argc,char** argv){
    try{return run(argc,argv);}
    catch(const std::bad_alloc&){std::cerr<<"AllocationError\n";return 2;}
    catch(const std::exception&){std::cerr<<"RuntimeError\n";return 2;}
}
