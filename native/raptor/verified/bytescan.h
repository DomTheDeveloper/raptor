#pragma once
// Applied to parsed statements only. The driver has already checked all
// parameters and emitted range checks. Never consume loops with extra effects.
namespace bytescan {
using namespace textpass;
inline bool guard(const S& t,const string& cond,const string& action,const string& arg="") {
    if(t.k!="if" || t.x!=parse_expr(cond) || t.body.size()!=1) return false;
    const S& a=t.body.front();
    return a.k==action && a.body.empty() && (arg.empty()?a.x==E{}:a.x==parse_expr(arg));
}
// Bounded scans returning a position after a delimiter. In the reverse form
// the loop may be empty (base >= high), in which case its result is high.
inline bool edge(const F& f,string& out){
    const auto& p=f.params;
    int n=capacity(p[0].type,"u8[=");
    if(n<1||n>262144)return false;
    string bound="int[0.."+to_string(n)+"]";
    if(p[1].type!=bound || p[2].type!=bound)return false;
    const auto &a=p[0].name,&lo=p[1].name,&hi=p[2].name;
    set<string> names{a,lo,hi};
    const auto &s=f.body;
    bool rev=s.size()==3;
    if(!rev && s.size()!=2)return false;
    const S& loop=s[rev?1:0];
    if(loop.k!="for" || loop.x!=parse_expr("range("+lo+","+hi+")")
       || s.back().k!="return" || !names.insert(loop.name).second)return false;
    const auto& t=loop.body;
    if(t.size()!=(rev?3u:1u))return false;
    const S& c=t[rev?1:0];
    Word sep;
    if(c.k!="if"||!op(c.x,"==")||!literal(c.x.a[1],sep)||sep>255)return false;
    const string byte=to_string(sep);
    if(!rev){
        if(!is(s.back().x,hi) || !guard(c,a+"["+loop.name+"]=="+byte,"return",loop.name+"+1"))return false;
    }else{
        const auto &v=s[0].name;
        if(s[0].k!="var"|| !s[0].type.empty() || !is(s[0].x,hi) || !names.insert(v).second
           || !is(s.back().x,v) || !guard(t[0],v+"<=0 or "+v+">"+to_string(n),"return","-1")
           || !guard(c,a+"["+v+"-1]=="+byte,"break")
           || t[2].k!="-="||!is(t[2].x,v)||!is(t[2].y,"1"))return false;
    }
    out=string("return ")+(rev?"rt_prev_edge":"rt_next_edge")+"(v_"+a+",v_"+lo+",v_"+hi+","+byte+");\n";
    return true;
}
inline bool lower(const vector<F>& fs,const F& f,string& out) {
    if(f.params.size()==3 && f.type=="int" && builtin(fs,"range"))return edge(f,out);
    if(f.params.size()!=5 || f.type!="int" || !builtin(fs,"range"))return false;
    const auto &p=f.params;
    int n=capacity(p[0].type,"u8[="), m=capacity(p[3].type,"u8[=");
    if(n<1||m<1||n>262144||m>262144)return false;
    string bound="int[0.."+to_string(n)+"]";
    if(p[1].type!=bound || p[2].type!=bound)return false;
    const auto &a=p[0].name,&lo=p[1].name,&hi=p[2].name,&b=p[3].name,&cnt=p[4].name;
    set<string> names{a,lo,hi,b,cnt};
    const auto &s=f.body;
    // Bounded contiguous append. Preserve the forward-copy behavior, including
    // the exact prefix written before returning an error on a full buffer.
    if(s.size()==3 && s[0].k=="var" && s[0].type.empty() && is(s[0].x,cnt)
        && p[4].type=="int[0.."+to_string(m)+"]" && s[1].k=="for"
        && s[1].x==parse_expr("range("+lo+","+hi+")") && s[2].k=="return"
        && is(s[2].x,s[0].name) && s[1].body.size()==3){
        auto &w=s[0].name,&j=s[1].name;
        const auto &t=s[1].body;
        if(!names.insert(w).second||!names.insert(j).second
           || !guard(t[0],w+" < 0 or "+w+" >= "+to_string(m),"return","-1")
           || t[1].k!="=" || t[1].x!=parse_expr(b+"["+w+"]") || t[1].y!=parse_expr(a+"["+j+"]")
           || t[2].k!="+=" || !is(t[2].x,w) || !is(t[2].y,"1"))return false;
        out="return rt_push_bytes(v_"+a+",v_"+lo+",v_"+hi+",v_"+b+",v_"+cnt+","+to_string(m)+"L);\n";
        return true;
    }
    // Literal search. Return the least matching index, or the caller's end.
    if(p[4].type!="int[1.."+to_string(m)+"]" || s.size()!=2 || s[0].k!="for"
       || s[0].x!=parse_expr("range("+lo+","+hi+")") || s[1].k!="return" || !is(s[1].x,hi))return false;
    const auto& t=s[0].body;
    if(t.size()!=4 || t[1].k!="var" || !t[1].type.empty() || !is(t[1].x,"1")
       || t[2].k!="for" || !range_to(t[2].x,parse_expr(cnt)))return false;
    auto &i=s[0].name,&j=t[2].name,&flag=t[1].name;
    if(!names.insert(i).second || !names.insert(j).second || !names.insert(flag).second
       || !guard(t[0],i+"+"+cnt+">"+hi,"break") || !guard(t[3],flag+"==1","return",i))return false;
    const auto& u=t[2].body;
    if(u.size()!=2 || !guard(u[0],i+"+"+j+">="+hi,"return",hi)
       || u[1].k!="if" || u[1].x!=parse_expr(a+"["+i+"+"+j+"]!="+b+"["+j+"]"))return false;
    const auto& miss=u[1].body;
    if(miss.size()!=2||miss[0].k!="="||!is(miss[0].x,flag)||!is(miss[0].y,"0")
       ||miss[1].k!="break"||miss[1].x!=E{})return false;
    out="return rt_literal(v_"+a+",v_"+lo+",v_"+hi+",v_"+b+",v_"+cnt+");\n";
    return true;
}
}
