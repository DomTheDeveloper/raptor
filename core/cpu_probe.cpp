// Resident unsigned sums of squares with the same vector operations as loopvector.
#include <cstdint>
#include <cstdio>
#include <ctime>
#include <cstdlib>
#include <cstring>
#if defined(__AVX512BW__) && defined(__AVX512VL__) && defined(__AVX512DQ__)
constexpr int count = 16384, reps = 128;
alignas(64) uint8_t src[count+1];
alignas(64) uint32_t words[count];
using fn = uint32_t (*)();
using A = uint32_t __attribute__((vector_size(32)));
using B = uint32_t __attribute__((vector_size(64)));
using C = uint8_t __attribute__((vector_size(8)));
using D = uint8_t __attribute__((vector_size(16)));
template<class V, class U, bool packed> __attribute__((noinline))
uint32_t reduce() {
    constexpr unsigned lanes = sizeof(V)/4;
    V acc{};
    for (unsigned i=0; i<count; i+=lanes) {
        V v;
        if constexpr (packed) {
            U raw;
            std::memcpy(&raw,src+1+i,sizeof raw);
            v = __builtin_convertvector(raw,V);
        } else std::memcpy(&v,words+i,sizeof v);
        acc += v*v;
    }
    uint32_t total = 0;
    for (unsigned i=0;i<lanes;i++) total+=acc[i];
    return total;
}
uint64_t clockns() {
    timespec t;
    if(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)) std::abort();
    return 1000000000ULL*t.tv_sec+t.tv_nsec;
}
__attribute__((noinline)) uint64_t trial(fn f,uint32_t expected) {
    const auto start=clockns();
    uint32_t err=0;
    for(int i=0;i<reps;++i) {
        __asm__ __volatile__("" ::: "memory");
        err |= f() ^ expected;
    }
    const auto elapsed=clockns()-start;
    if(err || !elapsed) std::abort();
    return elapsed;
}
int main(){
    uint32_t x=1357,refs[]={0,0};
    for(unsigned i=0;i<count;++i) {
        x=x*1664525u+1013904223u;
        words[i]=x;
        const uint32_t byte=src[i+1]=uint8_t(x>>24);
        refs[0]+=x*x;
        refs[1]+=byte*byte;
    }
    fn kernels[2][2]={{reduce<A,C,false>,reduce<B,D,false>},
                      {reduce<A,C,true>,reduce<B,D,true>}};
    for(int round=-2;round<17;++round) {
        for(int k=0;k<2;++k) {
            uint64_t t[2];
            for(int j=0;j<2;++j) {
                int index=(j+round+k+2)%2;
                t[index]=trial(kernels[k][index],refs[k]);
            }
            if(round>=0) std::printf("%d %llu %llu\n",k,(unsigned long long)t[0],(unsigned long long)t[1]);
        }
    }
}
#else
int main(){return 2;}
#endif
