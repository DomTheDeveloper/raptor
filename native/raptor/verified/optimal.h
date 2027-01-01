#pragma once
// Optimal, two byte inputs. Only called on admitted modules.
// Lower pure index-preserving loops to a finite straight-line program.
namespace optimal {
#include "optimal_index.h"
using namespace textpass;
struct Slot {char op;int a,b;long k;};
struct Program {
    vector<Slot> ops;
#ifdef RAPTOR_PLAN_ONLY
    bool checkedByte[64]={};
#endif
    map<string,int> refs;
    string i,x,y;
    bool supported=true;
    int add(char c,int a=0,int b=0,long k=0){
        if(ops.size()>=62){supported=false;return -1;}
        ops.push_back({c,a,b,k});return 1+int(ops.size());
    }
    int read(const E& e){
        if(!supported)return -1;
        if(e.a.empty()){
            auto it=refs.find(e.op);
            if(it!=refs.end())return it->second;
            Word k;
            if(literal(e,k))return add('c',0,0,k);
        }
        if(op(e,"[]") && is(e.a[1],i)){
            if(is(e.a[0],x))return 0;
            if(is(e.a[0],y))return 1;
        }
        if(call(e,"min",2)||call(e,"max",2)){
            int a=read(e.a[1]), b=read(e.a[2]);
            return add(is(e.a[0],"min")?'m':'M',a,b);
        }
        if(e.a.size()==2 && e.op.size()==1 && string("+-*/%").find(e.op[0])!=string::npos){
            int a=read(e.a[0]), b=read(e.a[1]);return add(e.op[0],a,b);
        }
        supported=false;return -1;
    }
    int eval(unsigned u,int target)const{
        long r[64];r[0]=u>>8;r[1]=u&255;int n=2;
        for(auto s:ops){
            long a=r[s.a],b=r[s.b],z=0;
            switch(s.op){
            case 'c':z=s.k;break;
            case 'm':z=min(a,b);break;
            case 'M':z=max(a,b);break;
            case '+':if(__builtin_add_overflow(a,b,&z))return -1;break;
            case '-':if(__builtin_sub_overflow(a,b,&z))return -1;break;
            case '*':if(__builtin_mul_overflow(a,b,&z))return -1;break;
            case '/':if(a<0||b<=0)return -1;z=a/b;break;
            case '%':if(a<0||b<=0)return -1;z=a%b;break;
            default:return -1;
            }
#ifdef RAPTOR_PLAN_ONLY
            if(checkedByte[n] && (unsigned long)z>255)return -1;
#endif
            r[n++]=z;
        }
        return r[target]<0||r[target]>255?-1:int(r[target]);
    }
};
inline int candidate(unsigned p,unsigned u){
    int r[5]={int(u>>8),int(u&255)};
    if(p<=1)return r[p];
    int n=2;
    for(;p;p>>=8){
        int i=(p>>2)&3,j=p&3;
        if(i>=n||j>=n||n>=5)return -1;
        int a=r[i],b=r[j],z;
        switch((p>>4)&15){
        case 1:z=min(a,b);break;case 2:z=max(a,b);break;
        case 3:z=(a+b+1)/2;break;case 4:z=min(a+b,255);break;
        case 5:z=max(a-b,0);break;case 6:z=a&b;break;
        case 7:z=a|b;break;case 8:z=a^b;break;
        case 9:z=(a+b)&255;break;case 10:z=(a-b)&255;break;
        default:return -1;
        }
        r[n++]=z;
    }
    return r[n-1];
}
inline bool match(const Program& a,int last,unsigned &answer){
    unsigned hash=2166136261u;
    for(auto u:probes){
        int x=a.eval(u,last);if(x<0)return false;
        hash=(hash^unsigned(x))*16777619u;
    }
    const auto *end=index_rows+sizeof(index_rows)/sizeof(*index_rows);
    const auto *it=lower_bound(index_rows,end,(unsigned long)hash<<32);
    while(it!=end && (*it>>32)==hash){
        unsigned p=*it++,u=0;
        for(;u<65536;++u){
            int v=a.eval(u,last);
            if(v<0||candidate(p,u)!=v)break;
        }
        if(u==65536){answer=p;return true;}
    }
    return false;
}
#ifndef RAPTOR_PLAN_ONLY
inline string compute(unsigned p,bool vec,string& s){
    if(p<=1)return "op"+to_string(p);
    int n=2;
    for(;p;p>>=8,++n){
        int k=((p>>4)&15)-1;
        string a="op"+to_string((p>>2)&3),b="op"+to_string(p&3);
        string z;
        if(k<=4)z=string(vec?"rpov":"rpos")+to_string(k)+"("+a+","+b+")";
        else z="("+a+string(1,"&|^+-"[k-5])+b+")";
        s+=string(vec?"rpovec ":"unsigned char ")+"op"+to_string(n)+"="+z+";\n";
    }
    return "op"+to_string(n-1);
}
inline bool select(const F& f,string& out){
    if(f.params.size()!=4||f.type!="int"||f.body.size()!=2||
       f.body[0].k!="for"||f.body[1].k!="return"||!is(f.body[1].x,"0")||
       !builtin(mod->functions,"min")||!builtin(mod->functions,"max"))return false;
    const auto& l=f.body[0];const auto& b=l.body;
    if(b.empty()||b.size()>32||!ident(l.name)||vars.count(l.name)||l.x.a.empty())return false;
    const auto& stop=l.x.a.back();
    if(!range_to(l.x,stop)||!stream::scalar(stop))return false;
    const auto& t=b.back();
    if(t.k!="="||!op(t.x,"[]")||!variable(t.x.a[0])||!is(t.x.a[1],l.name))return false;
    const string d=t.x.a[0].op;
    const auto& m=vars.at(stop.op);
    if(!stream::bytes(d)||!writable.count(d)||m.lo<0||m.hi>stream::bytes(d))return false;
    vector<string> inputs;
    for(auto& param:f.params)if(param.name!=d&&param.name!=stop.op){
        if(!stream::bytes(param.name)||m.hi>stream::bytes(param.name))return false;
        inputs.push_back(param.name);
    }
    if(inputs.size()!=2)return false;
    Program a;a.i=l.name;a.x=inputs[0];a.y=inputs[1];
    for(size_t j=0;j+1<b.size();j++){
        const auto& e=b[j];
        if(e.k!="let"||!e.type.empty()||!ident(e.name)||vars.count(e.name)||
            e.name==l.name||a.refs.count(e.name))return false;
        int ref=a.read(e.x);if(!a.supported)return false;a.refs[e.name]=ref;
    }
    int last=a.read(t.y);unsigned p;
    if(!a.supported||!match(a,last,p))return false;
    string proof=p<=1?to_string(p):"";
    for(unsigned q=p;q>1;q>>=8)
        proof+=to_string(((q>>4)&15)-1)+to_string((q>>2)&3)+to_string(q&3);
    string x=::variable(a.x),y=::variable(a.y),z=::variable(d),n=::variable(stop.op);
    string s="/* Optimal "+proof+" verified 65536 */\nlong oi=0;\n";
    // The block loads precede stores only when exact alias or disjoint.
    s+="if(rpobulk("+x+","+z+","+n+")&&rpobulk("+y+","+z+","+n+")){\n";
    s+="for(;oi+RPOLANES<="+n+";oi+=RPOLANES){\nrpovec op0,op1;\n";
    s+="__builtin_memcpy(&op0,"+x+"+oi,RPOLANES);\n__builtin_memcpy(&op1,"+y+"+oi,RPOLANES);\n";
    auto v=compute(p,true,s);
    s+="__builtin_memcpy("+z+"+oi,&"+v+",RPOLANES);\n}}\n";
    s+="for(;oi<"+n+";++oi){unsigned char op0="+x+"[oi],op1="+y+"[oi];\n";
    auto c=compute(p,false,s);
    s+=z+"[oi]="+c+";\n}\nreturn 0L;\n";
    out=move(s);return true;
}
#endif
}
