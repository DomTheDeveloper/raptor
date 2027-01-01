// RAPTOR checked two-plane kernel backend. A constrained object ABI,
// separate from the ordinary entry-point backend. Linux x86-64 only.
#include "syntax.h"
#include <elf.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#include <fcntl.h>
#include <openssl/sha.h>
#include <array>
#include <tuple>
#include <cerrno>
namespace textpass {
using Word=unsigned long;
bool is(const E&e,const string& s){return e.a.empty()&&e.op==s;}
bool op(const E&e,const string&s,size_t n=2){return e.op==s&&e.a.size()==n;}
bool call(const E&e,const string&s,size_t n){return op(e,"call",n+1)&&is(e.a[0],s);}
bool literal(const E&e,Word& k){
    if(!e.a.empty()||e.op.empty()||e.op.size()>18||e.op.find_first_not_of("0123456789")!=string::npos)return false;
    k=stoul(e.op);return true;
}
}
#define RAPTOR_PLAN_ONLY
#include "optimal.h"
#include "kernel_replay.h"
using namespace textpass;
struct Plan {
    enum Mode { Map, InPlace, Fold } mode=Map;
    int loops=1,spans=0;
    bool wideFold=false;
    unsigned vectorStep=0;  // Private pipeline entry only.
    // The two programs are interned in one SSA graph. Only commutative
    // operations may swap arguments. Slots 0 and 1 hold the input bytes.
    vector<array<int,3>> nodes;
    unsigned programs[2]={}; int result[2]={},inlineCount=0;
    void intern(unsigned p,int slot){
        programs[slot]=p;
        int refs[5]={0,1},n=2;
        if(p<=1){result[slot]=int(p);return;}
        for(;p;p>>=8){
            int k=((p>>4)&15)-1,a=refs[(p>>2)&3],b=refs[p&3];
            if(k!=4 && k!=9 && a>b)swap(a,b);
            array<int,3> key{k,a,b};
            auto it=find(nodes.begin(),nodes.end(),key);
            refs[n++]=2+int(it-nodes.begin());
            if(it==nodes.end())nodes.push_back(key);
        }
        result[slot]=refs[n-1];
    }
};
struct Extract {
    optimal::Program p;
    map<string,const F*> helpers;
    vector<int> bytes;
    Plan plan;
    map<string,int> lanes;
    int forwarded=-1;
    int fuel=256;
    using Env=map<string,int>;
    int read(const E& e,const Env& env,int depth=0){
        need(--fuel>=0&&depth<24,"kernel expression budget exceeded");
        if(e.a.empty()){
            Word x;if(literal(e,x))return p.add('c',0,0,x);
            need(env.count(e.op),"expected local byte value");return env.at(e.op);
        }
        if(op(e,"[]")){
            need(!depth&&is(e.a[1],p.i)&&e.a[0].a.empty(),"expected lane-local subscript");
            const string& id=e.a[0].op;
            if(id==p.x)return forwarded<0?0:forwarded;
            if(id==p.y)return 1;
            need(lanes.count(id),"read before production");
            return lanes.at(id);
        }
        if(e.op=="call"&&e.a.size()==3&&e.a[0].a.empty()){
            int a=read(e.a[1],env,depth),b=read(e.a[2],env,depth);
            string name=e.a[0].op;
            if(name=="min"||name=="max")return p.add(name=="min"?'m':'M',a,b);
            need(helpers.count(name),"expected an earlier pure two-byte helper");
            const auto& h=*helpers.at(name);
            bytes.push_back(a);bytes.push_back(b);
            Env local{{h.params[0].name,a},{h.params[1].name,b}};
            ++plan.inlineCount;
            int z=read(h.body[0].x,local,depth+1);bytes.push_back(z);return z;
        }
        need(e.a.size()==2&&e.op.size()==1&&string("+-*/%").find(e.op[0])!=string::npos,"unsupported kernel operation");
        int a=read(e.a[0],env,depth),b=read(e.a[1],env,depth);
        return p.add(e.op[0],a,b);
    }
    Plan pipeline(const F& f);
    Plan extract(const Module& m){
        const auto& fs=m.functions;
        need(fs.size()>=2&&m.constants.empty(),"kernel needs a map and an entry");
        for(auto& f:fs)need(f.name!="min"&&f.name!="max"&&f.name!="range","reserved builtin");
        auto& entry=fs.back();
        need(entry.params.empty()&&entry.type=="int"&&entry.body.size()==1&&entry.body[0].k=="return"&&is(entry.body[0].x,"0"),"expected constant zero entry");
        for(size_t j=0;j+2<fs.size();j++){
            auto& f=fs[j];
            need(f.params.size()==2&&f.params[0].type=="int[0..255]"&&f.params[1].type=="int[0..255]"&&
              f.type=="int[0..255]"&&f.body.size()==1&&f.body[0].k=="return","expected checked byte helper");
            helpers[f.name]=&f;
        }
        auto& f=fs[fs.size()-2];
        if(f.params.size()==3){plan.loops=0;return pipeline(f);}
        need(f.type=="int"&&f.params.size()==5&&f.params[4].type=="int[1..262144]"&&f.body.size()==2&&
             f.body[0].k=="for"&&f.body[1].k=="return"&&is(f.body[1].x,"0"),"expected two-input two-output loop");
        for(int j=0;j<4;j++)need(f.params[j].type=="u8[=262144]","expected fixed byte spans");
        const auto& l=f.body[0];p.x=f.params[0].name;p.y=f.params[1].name;p.i=l.name;
        need(call(l.x,"range",1)&&is(l.x.a[1],f.params[4].name)&&l.body.size()>=2&&ident(p.i),"expected range(n)");
        set<string> taken{p.i};for(auto& a:f.params)need(taken.insert(a.name).second,"shadowed parameter");
        Env vars;
        for(size_t j=0;j+2<l.body.size();j++){
            const auto& t=l.body[j];
            need(t.k=="let"&&t.type.empty()&&taken.insert(t.name).second,"expected immutable local");
            int r=read(t.x,vars);vars.emplace(t.name,r);
        }
        int r[2];
        for(int j=0;j<2;j++){
            const auto& t=l.body[l.body.size()-2+j];
            need(t.k=="="&&op(t.x,"[]")&&is(t.x.a[0],f.params[j+2].name)&&is(t.x.a[1],p.i),"expected ordered output stores");
            r[j]=read(t.y,vars);
        }
        return finish(r);
    }
    Plan finish(int r[2]){
        need(p.supported,"too many operations");
        // Keep every declared byte contract, even for intermediate helpers.
        // Both target evaluations traverse every slot. Check all helper
        // arguments and results on that traversal, including dead values.
        for(int t:bytes){need(t>=0&&t<64,"bad contract reference");p.checkedByte[t]=true;}
        unsigned codes[2];
        bool paired=replay::paired(p,r,codes,plan.mode==Plan::Fold);
        if(!paired){
            // This also handles multiple candidates with the same probe hash.
            for(int j=0;j<2;j++)
                need(optimal::match(p,r[j],codes[j]),"no exact Optimal program through three steps");
        }
        for(int j=0;j<2;j++)plan.intern(codes[j],j);
        if(!paired&&plan.mode==Plan::Fold){
            // SAD implements subtraction only with ordered results.
            // Maximum partial sum is 262144 * 255 = 66846720.
            for(unsigned u=0;u<65536;u++)
                if(optimal::candidate(codes[0],u)<optimal::candidate(codes[1],u))
                    throw runtime_error("difference may be negative");
        }
        return plan;
    }
};
#include "fusion.h"
#include "unordered_fold.h"
#include "kernel_cache.h"
#include "pipeline.h"
#include "specialize.h"
#include "kernel_elf.h"
#include "image.h"
// Reject out-of-scope subscripts before the general checker attempts a
// large range analysis. This gate never admits a source on its own.
static void preflight(const string& src){
    int line=0;
    for(size_t start=0;start<src.size();){
        size_t end=src.find('\n',start);
        if(end==string::npos)end=src.size();
        auto l=lex(src.substr(start,end-start),++line);
        start=end+1;
        need(l.t.size()<=512 && line<=2048 && l.indent<=16,"kernel source budget exceeded");
        if(l.indent==0||l.peek()=="var")continue;
        for(size_t i=0;i<l.t.size();i++)if(l.t[i]=="[")
            need(i+2<l.t.size()&&ident(l.t[i+1])&&l.t[i+2]=="]","expected a single loop index");
    }
}
// Swapping the two physical buffers is legal only if both checked
// result programs are invariant under transposition of the byte inputs.
static bool symmetric_pair(const Plan &plan){
    for(unsigned u=0;u<65536;u++){
        unsigned v=(u>>8)|((u&255)<<8);
        if(v<u)continue;
        for(int j=0;j<2;j++){
            int x=optimal::candidate(plan.programs[j],u);
            if(x<0||x!=optimal::candidate(plan.programs[j],v))return false;
        }
    }
    return true;
}
int main(int argc,char**argv){
    try{
        bool pipeline=argc==4&&!strcmp(argv[3],"--pipeline");
        need(argc==3||pipeline,"expected source and output");
        need(__builtin_cpu_supports("avx512bw")&&__builtin_cpu_supports("bmi2"),"kernel needs AVX-512BW and BMI2");
        string root=selfdir(),source=readPath(argv[1],1<<20);
        need(source.find('\0')==string::npos&&!source.empty(),"invalid input");
        if(pipeline){
            Pipeline flow;flow.parse(source);
            preflight(source);Module module(source);
            Plan plan=Extract{}.extract(module);flow.validate(module,plan);
            checkSource(root,source);
            // A fresh input pair is never observed after the sink. For a
            // rolling gzip consumer put the first output in the short-lived
            // plane. For contiguous compression put it in the first plane.
            // Large level-one streams reserve whole input pairs in the queue.
            // Store directly in wire order so inflation, CRC and tokenization
            // each take one contiguous span. The serial fallback still tiles.
            bool wholePair=flow.adapter=="gz"&&flow.schedule.second==1&&flow.schedule.first>=65536;
            if(flow.adapter=="gz"||flow.adapter=="fastgz"||flow.adapter=="members"){
                unsigned desired=flow.adapter=="gz"&&!wholePair;
                if(flow.schedule.reverse!=desired){
                    swap(plan.result[0],plan.result[1]);
                    swap(plan.programs[0],plan.programs[1]);
                    flow.schedule.reverse=desired;
                }
            }
            // Video dispatches whole rows. Compression passes whole planes
            // or full tiles followed by a remainder. Their common divisor
            // proves the SIMD block size even for the final call.
            if(plan.mode==Plan::InPlace){
                unsigned lengths=flow.schedule.first|flow.schedule.tile;
                if(!(lengths%256))plan.vectorStep=256;
                else if(!(lengths%128))plan.vectorStep=128;
                else if(!(lengths%64))plan.vectorStep=64;
            }
            // Only the checked, side-effect-free two-plane graph can be
            // replayed or partitioned. Keep the public kernel ABI general.
            if(plan.mode==Plan::Fold){
                auto count=plan.nodes.size();
                simplify_fold(plan);
                fprintf(stderr,"fold operations=%zu->%zu\n",count,plan.nodes.size());
                plan.wideFold=true;
                flow.schedule.policy=RP_ROWVIEW;
                if(flow.schedule.first<=4096)flow.schedule.policy|=RP_PARTITION;
            }else if(flow.adapter=="av"){
                flow.schedule.policy=RP_REUSE;
                // Independent outputs can feed separate digest contexts once
                // their last shared operation (the in-place map) has finished.
                if(flow.schedule.first*flow.schedule.second>=(1u<<20))
                    flow.schedule.policy|=RP_PLANES|RP_AHEAD;
            }else if((flow.adapter=="members"||flow.adapter=="fastgz")&&
                     flow.schedule.first>=65536&&!flow.schedule.reverse){
                flow.schedule.policy=RP_BATCH;
                if(flow.adapter=="members"||flow.schedule.second==1)flow.schedule.policy|=RP_RELEASE;
            }
            // Only fastgzip permits a different single-member encoding.
            // The direct block writer owns finality and byte padding.
            if(flow.adapter=="fastgz"&&flow.schedule.second==1&&!flow.schedule.reverse)
                flow.schedule.policy|=RP_JOIN;
            // Only the fixed level-one configuration admits the four-probe
            // matcher. Other levels retain the installed zlib adapter.
            if(flow.adapter=="gz"&&flow.schedule.second==1){
                flow.adapter="gzword";
                if(wholePair){
                    flow.schedule.policy|=RP_TOKENS;
                    if(symmetric_pair(plan))flow.schedule.policy|=RP_SYMMETRIC;
                }
            }
            const char* specialize=getenv("RAPTOR_SPECIALIZE");
            if(specialize&&!strcmp(specialize,"1")){
                flow.link(root,specializedUnit(flow,plan),argv[2],true);
                fprintf(stderr,"specialized %s nodes=%zu policy=%u\n",flow.adapter.c_str(),plan.nodes.size(),flow.schedule.policy);
            }else if(!emitImage(root,flow,plan,argv[2]))flow.link(root,object(plan,&flow.schedule),argv[2]);
            fprintf(stderr,"fused %s %s loops=%d->1 tile=%u scratch=%d->0 step=%u\n",flow.adapter.c_str(),
                    flow.fn.c_str(),plan.loops,flow.schedule.tile,plan.spans*262144,plan.vectorStep);
            return 0;
        }
        Cache cache(root,source);
        string obj,receipt;
        if(!cache.get(obj,receipt)){
            preflight(source);
            Module m(source);
            Plan plan=Extract{}.extract(m);
            // Unsupported loops and out-of-range calls fail cheaply.
            // An exact arithmetic plan is insufficient for admission.
            // Check the same source with the full frontend before emission.
            checkSource(root,source);
            obj=object(plan);
            receipt="calls="+to_string(plan.inlineCount)+" shared_ops="+to_string(plan.nodes.size())+
                " code0="+to_string(plan.programs[0])+" code1="+to_string(plan.programs[1]);
            if(plan.mode!=Plan::Map)receipt+=" loops="+to_string(plan.loops)+"->1 eliminated_bytes="+
                to_string(plan.spans*262144)+" layout="+(plan.mode==Plan::Fold?"register-sum":"in-place");
            cache.put(obj,receipt);
            fprintf(stderr,"checked %s\n",receipt.c_str());
        }else fprintf(stderr,"cached %s\n",receipt.c_str());
        installFile(argv[2],obj);
        return 0;
    }catch(const exception& e){fprintf(stderr,"kernel: %s\n",e.what());return 1;}
}
