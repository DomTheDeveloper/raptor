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
static void check_encoder_policy(){
    Pipeline f{};
    Plan p{};
    p.mode=Plan::InPlace;
    p.vectorStep=256;
    p.result[0]=0;p.result[1]=1;
    auto enabled=[&](const char *flag){
        return specializedUnit(f,p).find(flag)!=string::npos;
    };
    f.adapter="members";f.schedule.first=65536;f.schedule.second=1;
    unsetenv("RAPTOR_MEMBER_ENCODER");
    need(!enabled("#define RP_MEMBER_ENCODER "),"unexpected private encoder");
    setenv("RAPTOR_MEMBER_ENCODER","1",1);
    for(unsigned level:{1u,2u,6u,9u})for(unsigned width:{1u,65535u,65536u,65537u,262144u}){
        f.schedule.first=width;f.schedule.second=level;
        need(enabled("#define RP_MEMBER_ENCODER ")==(level==1&&width>=65536),
             "wrong gzip member encoder");
        need(!enabled("#define RP_DRAIN "),"member selected segment writer");
    }
    f.adapter="fastgz";f.schedule.second=1;
    for(unsigned policy:{0u,unsigned(RP_JOIN),unsigned(RP_JOIN|RP_RELEASE)}){
        f.schedule.policy=policy;
        need(enabled("#define RP_DRAIN ")==bool(policy&RP_JOIN),"wrong segment writer");
        need(!enabled("#define RP_MEMBER_ENCODER "),"segment selected member encoder");
    }
}
int main(){
    check_encoder_policy();
    unsetenv("RAPTOR_MEMBER_ENCODER");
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
