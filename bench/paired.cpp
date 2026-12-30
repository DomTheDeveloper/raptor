// Both generated implementations have separate translation units and no LTO.
#include <gmpxx.h>
#include <chrono>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
extern "C" bool before(const mpz_class&, const mpz_class&, mpz_class&);
extern "C" bool after(const mpz_class&, const mpz_class&, mpz_class&);
int main(){
    constexpr int n=1024;
    std::vector<mpz_class> x(n),y(n),z(n);
    std::uint64_t state=0x1bf344788fd11a3c;
    for(int k : {15,256,4096}) {
        for(int j=0;j<n;j++) {
            state=state*6364136223846793005ULL+1;
            x[j]=(long)(state%32767+1);y[j]=(long)((state>>21)%32767+1);
            x[j]<<=k-15;y[j]<<=k-15;
            if(j&1)x[j]=-x[j];
            if(j&2)y[j]=-y[j];
        }
        int runs=k==15?128:k==256?8:1;
        for(int trial=-2;trial<25;trial++) {
            double ns[2]={0,0};
            for(int q=0;q<2;q++) {
                int variant=q^((trial+2)&1);
                auto call=variant?after:before;
                auto start=std::chrono::steady_clock::now();
                for(int rep=0;rep<runs;rep++)
                    for(int j=0;j<n;j++)if(!call(x[j],y[j],z[j]))return 2;
                auto end=std::chrono::steady_clock::now();
                ns[variant]=std::chrono::duration<double,std::nano>(end-start).count()/(n*runs);
                if(z!=x)return 3;
            }
            if(trial>=0)std::printf("%d,%d,%d,%.6f,%.6f\n",k,trial,n*runs,ns[0],ns[1]);
        }
    }
}
