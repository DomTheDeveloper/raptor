#pragma once
// Independent finite conversions and counted affine residue sequences.
// Reject unproved shapes. The ordinary word-profile loop is the fallback.
namespace rap_lanes {
struct Miss {};
static void check(bool b){if(!b)throw Miss{};}
static bool scalar(const Type& t) {
    return (t.base=="int" || t.base=="unlimint") && t.dims.empty();
}
static bool leaf(const E& a){return a.a.empty() && ident(a.op);}
static bool bin(const E& a,const char *op){return a.op==op && a.a.size()==2;}
static bool int_decl(const S& s){return s.type.empty()||s.type=="int"||s.type=="unlimint";}

// Bind only total integer arithmetic and fixed-size array loads. The entire
// batch must be valid before any of its ordered updates can become visible.
// Arithmetic in the vector map is unsigned so speculative lanes cannot
// introduce signed overflow. Cast back to the signed word before real().
struct Finite {
    const S& loop;
    long bound=0;
    map<string,string> local;
    set<string> readset,writes;
    string prelude;
    explicit Finite(const S& s):loop(s){}
    string input(const E& a, bool store) {
        check(bin(a,"[]") && leaf(a.a[0]) && leaf(a.a[1]));
        string base=a.a[0].op, index=a.a[1].op;
        check(vars.count(base));
        const auto& ty=vars.at(base);
        check((ty.base=="int"||ty.base=="unlimint") && ty.dims.size()==1);
        if(index==loop.name) check(ty.dims[0]>=bound);
        else{
            check(vars.count(index) && !writable.count(index));
            const auto& ix=vars.at(index);
            check(scalar(ix) && ix.lo>=0 && ix.hi<ty.dims[0]);
        }
        if (store){
            check(writable.count(base));writes.insert(base);
        }else readset.insert(base);
        return variable(base);
    }
    // Propagate an absolute limit from the checked loads through every
    // integer subexpression. Refuse the vector map if any bound is too wide.
    map<string,long> bounds;
    static constexpr long coord=1000000000;
    long magnitude(const E& e){
        long v;
        if(number(e,v)){check(v!=LONG_MIN);return v<0?-v:v;}
        if(leaf(e)){check(bounds.count(e.op));return bounds.at(e.op);}
        if(bin(e,"[]"))return coord;
        check(bin(e,"+")||bin(e,"-")||bin(e,"*"));
        __int128 a=magnitude(e.a[0]),b=magnitude(e.a[1]);
        __int128 result=e.op=="*"?a*b:a+b;
        check(result<=LONG_MAX);
        return (long)result;
    }
    string word(const E& e) {
        long v;
        if(number(e,v))return "((rp_u8){0}+(unsigned long)"+lit(v)+")";
        if(leaf(e)){check(local.count(e.op));return local.at(e.op);}
        if(bin(e,"[]")){
            string name=input(e,false),ix=e.a[1].op;
            if(guardWords&&ix!=loop.name){
                string value=name+"["+variable(ix)+"]";
                prelude+="if("+value+"< -1000000000L||"+value+">1000000000L)break;\n";
            }
            if(ix!=loop.name)return "((rp_u8){0}+(unsigned long)"+name+"["+variable(ix)+"])";
            string id=uniqueName();
            prelude+="rp_u8 "+id+"=(rp_u8)__builtin_ia32_loaddqudi512_mask((const long long*)("+name+"+"+variable(ix)+"),(rp_i8){0},rp_mask);\n";
            if(guardWords)
                prelude+="if(__builtin_ia32_ucmpq512_mask("+string("(rp_i8)(")+id+
                     "+1000000000ULL),(rp_i8)((rp_u8){0}+2000000000ULL),6,rp_mask))break;\n";
            return id;
        }
        check(bin(e,"+")||bin(e,"-")||bin(e,"*"));
        string left=word(e.a[0]),right=word(e.a[1]);
        return "("+left+e.op+right+")";
    }
    string realpart(const E& e) {
        long n;
        if(number(e,n))return "((rp_f8){0}+(double)"+lit(n)+")";
        if(guardWords&&callof(e,"real",1))magnitude(e.a[1]);
        if(callof(e,"real",1))
            return "__builtin_convertvector((rp_i8)"+word(e.a[1])+",rp_f8)";
        if(callof(e,"sqrt",1))
            return "__builtin_ia32_sqrtpd512_mask("+realpart(e.a[1])+",(rp_f8){0},255,4)";
        check(bin(e,"+")||bin(e,"-")||bin(e,"*")||bin(e,"/"));
        // Never turn an integer subexpression into floating-point arithmetic.
        check(!number(e.a[0],n)||!number(e.a[1],n));
        string left=realpart(e.a[0]),right=realpart(e.a[1]);
        return "("+left+e.op+right+")";
    }
    string emit() {
        auto& b=loop.body;
        check(!b.empty()&&b.back().k=="match"&&ident(loop.name));
        check(callof(loop.x,"range",1)||callof(loop.x,"range",2));
        check(number(loop.x.a.back(),bound)&&bound>=8&&bound<=262144);
        auto& match=b.back();
        check(callof(match.x,"finite_int",1)&&match.body.size()==2&&
              match.body[0].k=="ok"&&match.body[1].k=="err");
        const auto& yes=match.body[0];
        check(!yes.body.empty());
        for(const auto& a:yes.body){
            check((a.k=="+="||a.k=="-=")&&a.y==E{yes.name,{}});
            input(a.x,true);
        }
        for(size_t j=0;j+1<b.size();++j){
            auto& v=b[j];
            check(v.k=="let" && int_decl(v) && !local.count(v.name));
            if(guardWords)bounds[v.name]=magnitude(v.x);
            string op=word(v.x),id=uniqueName();
            local[v.name]=id;
            prelude+="const rp_u8 "+id+"="+op+";\n";
        }
        string result=realpart(match.x.a[1]);
        check(!readset.empty());
        string i=variable(loop.name),guard=i+">=0";
        // Fixed arrays can be passed by reference to several parameters.
        for(auto& x:readset) for(auto& y:writes){
            check(x!=y);
            guard+=" && (&"+variable(x)+"[0]!=&"+variable(y)+"[0])";
        }
        string start=loop.x.a.size()==2?"0L":expr(loop.x.a[1]);
        // Validate the source even for an entirely vector-sized trip.
        bindVar(loop.name,Type{});
        string scalar_tail=scoped(b);
        vars.erase(loop.name);
        string r="{long "+i+"="+start+";\n#if defined(__AVX512DQ__) && defined(__AVX512F__)\n";
        r+=R"(typedef unsigned long long rp_u8 __attribute__((vector_size(64)));
typedef long long rp_i8 __attribute__((vector_size(64)));
typedef double rp_f8 __attribute__((vector_size(64)));
rp_u8 rp_total={0};
)";
        r+="if("+guard+") for(;"+i+"<"+lit(bound)+";"+i+"+=8){\n";
        r+="unsigned char rp_mask="+i+"<="+lit(bound-8)+"?255:((1u<<("+lit(bound)+"-"+i+"))-1u);\n";
        r+=prelude+"rp_f8 rp_z="+result+";\n";
        // The hardware conversion returns the indefinite word on an invalid
        // input. Only exact round trips pass, including the valid -2^63.
        // Bad lanes cause the entire batch to be retried by the scalar path.
        r+=R"(rp_i8 rp_answers=__builtin_ia32_cvttpd2qq512_mask(rp_z,(rp_i8){0},rp_mask,4);
if(__builtin_ia32_cmppd512_mask(rp_z,__builtin_convertvector(rp_answers,rp_f8),0,rp_mask,4)!=rp_mask) break;
rp_total+=(rp_u8)rp_answers;
)";
        if(guardWords){
            // Commit in the original iteration and statement order. Checked
            // addition handles nonuniform outputs and any overlapping writes.
            r+="for(long rp_lane=0;rp_lane<8&&"+i+"+rp_lane<"+lit(bound)+";++rp_lane){\n";
            for(const auto& a:yes.body){
                string index=a.x.a[1].op;
                string dest=variable(a.x.a[0].op)+"["+variable(index)+(index==loop.name?"+rp_lane":"")+"]";
                r+=dest+"="+string(a.k=="+="?"r_add(":"r_sub(")+dest+",(long)rp_answers[rp_lane]);\n";
            }
            return r+"}}\n#endif\nfor(;"+i+"<"+lit(bound)+";++"+i+")"+scalar_tail+"}\n";
        }
        // All contributions are unconditional word additions and subtractions.
        // No map reads the targets, so even aliased targets commute modulo 2^64.
        string finish;
        for(const auto& a:yes.body){
            string name=variable(a.x.a[0].op),index=a.x.a[1].op;
            if(index==loop.name){
                string ptr="(long long*)("+name+"+"+i+")";
                r+="{rp_u8 rp_cur=(rp_u8)__builtin_ia32_loaddqudi512_mask("+ptr+",(rp_i8){0},rp_mask);"
                    "rp_cur"+a.k+"(rp_u8)rp_answers;__builtin_ia32_storedqudi512_mask("+ptr+",(rp_i8)rp_cur,rp_mask);}\n";
            }else finish+=name+"["+variable(index)+"]"+a.k+"(long)rp_sum;\n";
        }
        r+="}\n";
        if(!finish.empty()){
            r+=R"(rp_total+=__builtin_shufflevector(rp_total,rp_total,4,5,6,7,0,1,2,3);
rp_total+=__builtin_shufflevector(rp_total,rp_total,2,3,0,1,6,7,4,5);
unsigned long rp_sum=rp_total[0]+rp_total[1];
)"+finish;
        }
        return r+"#endif\nfor(;"+i+"<"+lit(bound)+";++"+i+")"+scalar_tail+"}\n";
    }
};
// Repeated nonnegative affine modular updates can share the value at the
// beginning of each iteration. Each intermediate read still sees its own
// residue. Use 32-bit arithmetic only after proving every narrowed value.
struct Interval { long lo,hi; };
static Interval fit(long lo,long hi){
    check(-INT_MAX<=lo&&lo<=hi&&hi<=INT_MAX);
    return {lo,hi};
}
struct Item {string id;Interval p; bool mut=false;};
using Env=map<string,Item>;
struct Affine {
    const S& loop;
    string state,seed,code;
    long modulus=0,hi=0;
    map<const S*,pair<long,long>> jumps;
    map<string,long> inc;
    set<string> modified;
    bool sizing=true;
    explicit Affine(const S& s):loop(s){}
    static long positive(const E& e){
        long z;check(number(e,z)&&z>=0&&z<=INT_MAX);return z;
    }
    // Collect only unconditional updates of one state. No user calls,
    // indexed stores, loop exits, or unobserved changes in branches.
    void collect(const vector<S>& body,bool top=true) {
        for(const auto& x:body){
            if(x.k=="if"){collect(x.body,false);continue;}
            if(x.k=="let"||x.k=="var"){check(int_decl(x));continue;}
            check(leaf(x.x));
            auto n=x.x.op;
            if(n==state){
                check(top&&x.k=="="&&bin(x.y,"%"));
                const auto& rhs=x.y.a[0];
                check(positive(x.y.a[1])==modulus&&bin(rhs,"+"));
                const auto& p=rhs.a[0];
                check(bin(p,"*")&&p.a[1]==x.x);
                auto a=positive(p.a[0]),b=positive(rhs.a[1]);
                jumps[&x]={a,b};
            }else if(vars.count(n)){
                check((x.k=="+="||x.k=="-=")&&writable.count(n)&&scalar(vars.at(n)));
                inc[n]=0;modified.insert(n);
            }else check(x.k=="=");
        }
    }
    static Item eval(const E& e,const Env& env) {
        long n;
        if(number(e,n))return {to_string(n),fit(n,n)};
        if(leaf(e)){
            check(env.count(e.op)!=0);
            return env.at(e.op);
        }
        if(e.op=="-"&&e.a.size()==1){
            auto a=eval(e.a[0],env);
            return {"(-("+a.id+"))",fit(-a.p.hi,-a.p.lo)};
        }
        check(e.a.size()==2);
        auto a=eval(e.a[0],env),b=eval(e.a[1],env);
        auto x=a.p,y=b.p;
        string id="("+a.id+" "+e.op+" "+b.id+")";
        if(e.op=="+")return {id,fit(x.lo+y.lo,x.hi+y.hi)};
        if(e.op=="-")return {id,fit(x.lo-y.hi,x.hi-y.lo)};
        if(e.op=="*"){
            long a=x.lo*y.lo,b=x.lo*y.hi,c=x.hi*y.lo,d=x.hi*y.hi;
            return {id,fit(min({a,b,c,d}),max({a,b,c,d}))};
        }
        if(e.op=="%"){
            check(y.lo==y.hi&&y.lo>0);
            if(x.lo>=0)id="((int)((unsigned)("+a.id+") % "+b.id+"))";
            return {id,fit(x.lo<0?1-y.hi:0,x.hi>0?y.hi-1:0)};
        }
        check(Line::precedence(e.op)==4);
        return {id,fit(0,1)};
    }
    void walk(const vector<S>& body,Env& env,string mask=""){
        for(auto& x:body){
            if(x.k=="if"){
                auto sub=env;
                // Conditional additive updates that cannot trap or read an
                // accumulator can use a single all-ones/zero mask.
                bool simple=all_of(x.body.begin(),x.body.end(),[&](const S& a){
                    return (a.k=="+="||a.k=="-=")&&inc.count(a.x.op);
                });
                string pred;
                if(!sizing){
                    auto cond=eval(x.x,env);
                    if(simple){
                        pred=uniqueName();
                        code+="int "+pred+"=-(("+cond.id+")!=0);\n";
                    }else code+="if("+cond.id+"){\n";
                }
                walk(x.body,sub,pred);
                if(!sizing&&!simple)code+="}\n";
                for(auto& [name,v]:env){
                    auto a=v.p,b=sub.at(name).p;
                    v.p=fit(min(a.lo,b.lo),max(a.hi,b.hi));
                }
                continue;
            }
            if(x.k=="let"||x.k=="var"){
                check(!env.count(x.name)&&!vars.count(x.name)&&!mod->constants.count(x.name));
                auto e=eval(x.x,env);
                string id=uniqueName();
                env[x.name]={id,e.p,x.k=="var"};
                if(!sizing)code+="int "+id+"="+e.id+";\n";
                continue;
            }
            auto n=x.x.op;
            if(n==state){
                if(!sizing){
                    auto [a,b]=jumps.at(&x);
                    bool power=(modulus&(modulus-1))==0;
                    code+=env.at(n).id+"=(int)(("+to_string(a)+(power?"u":"ull")+"*"+seed+"+"+
                          to_string(b)+"u)"+(power?" & "+to_string(modulus-1):" % "+to_string(modulus))+"u);\n";
                }
                continue;
            }
            auto rhs=eval(x.y,env);
            if(inc.count(n)){
                if(sizing){
                    inc[n]+=max(-rhs.p.lo,rhs.p.hi);
                    check(inc[n]<=INT_MAX);
                }else{
                    code+=env.at(n).id+x.k+(mask.empty()?rhs.id:"("+mask+"&("+rhs.id+"))")+";\n";
                }
            }else{
                check(env.count(n)&&env.at(n).mut);
                env.at(n).p=rhs.p;
                if(!sizing)code+=env.at(n).id+"="+rhs.id+";\n";
            }
        }
    }
    string emit(){
        check(ident(loop.name)&&!vars.count(loop.name)&&!mod->constants.count(loop.name));
        check(callof(loop.x,"range",1)&&leaf(loop.x.a[1]));
        string end=loop.x.a[1].op;
        check(vars.count(end)&&!writable.count(end)&&scalar(vars.at(end)));
        hi=vars.at(end).hi;check(vars.at(end).lo>=0&&hi>0&&hi<=INT_MAX);
        const auto& first=loop.body[0];
        check(first.k=="="&&leaf(first.x)&&bin(first.y,"%"));
        state=first.x.op;modulus=positive(first.y.a[1]);
        check(modulus>0&&writable.count(state)&&vars.count(state)&&scalar(vars.at(state)));
        modified.insert(state);
        collect(loop.body);check(jumps.size()>=2);
        long A=1,B=0;
        for(const auto& x:loop.body)if(jumps.count(&x)){
            auto [a,b]=jumps.at(&x);
            // Products of two nonnegative int32 values plus one int32
            // offset are always representable as signed 64-bit words.
            A=A*a%modulus;B=(B*a+b)%modulus;
            jumps[&x]={A,B};
        }
        // Require straight-line dominating declarations of the carry state.
        // A copied or nested loop with unknown initial values is declined.
        const F* owner=nullptr;
        for(const auto& f:mod->functions)
            for(const auto& x:f.body)if(&x==&loop)owner=&f;
        check(owner!=nullptr);
        Env initial;
        for(const auto& p:owner->params)if(vars.count(p.name)){
            const auto& ty=vars.at(p.name);
            if(scalar(ty)&&ty.lo>=-INT_MAX&&ty.hi<=INT_MAX)
                initial[p.name]={"((int)"+variable(p.name)+")",fit(ty.lo,ty.hi)};
        }
        check(initial.count(end));
        for(const auto& x:owner->body){
            if(&x==&loop)break;
            check((x.k=="let"||x.k=="var")&&int_decl(x)&&vars.count(x.name));
            const auto e=eval(x.x,initial);
            initial[x.name]={"((int)"+variable(x.name)+")",e.p};
        }
        check(initial.count(state)&&initial.at(state).p.lo>=0&&initial.at(state).p.hi<modulus);
        Env env=initial;
        env[state]={uniqueName(),fit(0,modulus-1)};
        auto idx=uniqueName();
        env[loop.name]={idx,fit(0,hi-1)};
        for(auto& [n,c]:inc)env.erase(n);
        auto sizing_env=env;
        walk(loop.body,sizing_env);
        sizing=false;
        // No accumulator reads were admitted in any step amount, including
        // transitive reads via locals. Bound all partial sums on all paths.
        for(auto& [n,c]:inc){
            check(initial.count(n)!=0);
            auto p=initial.at(n).p;
            env[n]={uniqueName(),fit(p.lo-c*hi,p.hi+c*hi)};
        }
        code="{ /* affine residue stream */\n";
        for(auto& n:modified)code+="int "+env.at(n).id+"="+initial.at(n).id+";\n";
        seed=uniqueName();
        code+="for(int "+idx+"=0;"+idx+"<"+env.at(end).id+";++"+idx+"){\nunsigned "+seed+
              "=(unsigned)"+env.at(state).id+";\n";
        walk(loop.body,env);
        code+="}\n";
        for(auto& n:modified)code+=variable(n)+"="+env.at(n).id+";\n";
        return code+"}\n";
    }
};
}
static bool lanes(const S& s,string& out){
    if(s.k!="for"||s.body.empty())return false;
    if(s.body.back().k=="match"){
        try{out=rap_lanes::Finite(s).emit();return true;}catch(rap_lanes::Miss&){}
    }
    if(s.body[0].k=="=" && s.body[0].y.op=="%"){
        try{out=rap_lanes::Affine(s).emit();return true;}catch(rap_lanes::Miss&){}
    }
    return false;
}
