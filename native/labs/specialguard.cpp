// Exercise exactly the inline function emitted by the compiler in isolation.
// The production path also validates the source and compiles a real driver.
#define main compiler_entry
#include "../raptor/verified/kernel.cpp"
#undef main

static void emit(const Plan& plan,const string& name){
    Pipeline f;
    f.adapter=plan.mode==Plan::Fold?"sql":"av";
    string unit=specializedUnit(f,plan);
    auto start=unit.find("static inline"),end=unit.find("#define raptor_",start);
    need(start!=string::npos&&end!=string::npos,"missing inline transform");
    printf("#define rp_apply %s_inline\n%s#undef rp_apply\n"
           "long %s(U*a,U*b,long n){return %s_inline(a,b,n);}\n",
           name.c_str(),unit.substr(start,end-start).c_str(),name.c_str(),name.c_str());
}
int main(){
    puts("#include <immintrin.h>\n#include <stdint.h>\ntypedef unsigned char U;");
    for(string file:{"stream","fold"}){
        string input=readPath("labs/"+file+".rap",1<<20);
        Module module(input);
        Plan p=Extract{}.extract(module);
        if(p.mode==Plan::Fold)simplify_fold(p);
        else p.vectorStep=256;
        emit(p,file=="stream"?"raptor_inplace":"raptor_fold");
    }
    for(int i=0;i<10;i++){
        Plan p;
        p.mode=Plan::InPlace;
        p.intern(((i+1)<<4)|1,0);
        p.intern(((i+1)<<4)|4,1);
        emit(p,"op"+to_string(i));
    }
    puts(R"(
#include <assert.h>
#include <stdio.h>
static int scalar(int k,int a,int b){
    switch(k){
    case 0:return a<b?a:b;
    case 1:return a>b?a:b;
    case 2:return (a+b+1)/2;
    case 3:return a+b<255?a+b:255;
    case 4:return a>b?a-b:0;
    case 5:return a&b;
    case 6:return a|b;
    case 7:return a^b;
    case 8:return (a+b)&255;
    default:return (a-b)&255;
    }
}
int main(void){
    long (*ops[])(U*,U*,long)={op0,op1,op2,op3,op4,op5,op6,op7,op8,op9};
    U a[65599],b[65599];
    for(int k=0;k<10;k++){
        for(int i=0;i<65599;i++){a[i]=i>>8;b[i]=i;}
        assert(!ops[k](a,b,65599));
        for(int i=0;i<65599;i++){
            int x=(i>>8)&255,y=i&255;
            assert(a[i]==scalar(k,x,y)&&b[i]==scalar(k,y,x));
        }
    }
    puts("PASS 10 generated vector operations on all 65536 input pairs, both operand orders and masked tails");
}
)");
}
