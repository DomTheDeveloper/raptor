#pragma once
// Local, typed loop substitutions. Only called after full-source admission.
// A failed match leaves both scope and code generation unchanged.
namespace stream {
using namespace textpass;
inline int bytes(const string& name) {
    auto it=vars.find(name);
    return it!=vars.end()&&it->second.base=="u8"&&it->second.dims.size()==1 ?
        int(it->second.dims[0]):0;
}
inline bool scalar(const E& x){
    auto i=vars.find(x.op);
    return x.a.empty() && i!=vars.end() && i->second.dims.empty() && i->second.base=="int";
}
// Proved reverse byte maps. Bind operands by role, never by a source name.
// Restrict to a complete single-effect function with checks in its prologue.
inline bool reverse_bytes(const F& f,string& out){
    const auto& b=f.body;
    if(f.params.size()!=3 || f.type!="int" || b.size()!=2 ||
       b[0].k!="for" || b[1].k!="return" || !is(b[1].x,"0"))return false;
    const S& l=b[0];
    if(!ident(l.name)||vars.count(l.name)||l.x.a.empty())return false;
    const E& stop=l.x.a.back();
    if(!range_to(l.x,stop)||!scalar(stop))return false;
    const auto& body=l.body;
    if(body.size()!=1 && body.size()!=3)return false;
    const auto& put=body.back();
    if(put.k!="=" || !op(put.x,"[]") || !variable(put.x.a[0]) ||
       !is(put.x.a[1],l.name))return false;
    const bool invert=op(put.y,"-") && is(put.y.a[0],"255");
    const E& get=invert?put.y.a[1]:put.y;
    if(!op(get,"[]") || !variable(get.a[0]))return false;
    const string& src=get.a[0].op;
    const string& dst=put.x.a[0].op;
    const auto& count=vars.at(stop.op);
    if(!bytes(src)||!bytes(dst)||!writable.count(dst)||count.lo<0 ||
       count.hi>bytes(src)||count.hi>bytes(dst))return false;
    // For 0 <= i < n, n-1-i is in [0,n). No observable guard can fail.
    E index=parse_expr(stop.op+"-1-"+l.name);
    if(body.size()==3){
        const string& j=body[0].name;
        if(body[0].k!="let" || !body[0].type.empty() || !ident(j) || vars.count(j) ||
           j==l.name || body[0].x!=index || !is(get.a[1],j) ||
           !bytescan::guard(body[1],j+"<0 or "+j+">="+to_string(bytes(src)),"return","-1"))return false;
    }else if(get.a[1]!=index)return false;
    out="rt_reverse_bytes("+::variable(src)+","+::variable(dst)+","+expr(stop)+
        (invert?",255);\n":",0);\n")+"return 0L;\n";
    return true;
}

// Reduce a checked, fixed-length little-endian 24-bit sum. All terms
// are nonnegative, and floor(262144/3)*16777215 is below LONG_MAX.
// No call, aliasing store, side exit or checked overflow can be skipped.
inline bool packed_sum(const F& f,string& out){
    const auto& b=f.body;
    if(f.params.size()!=1 || f.type!="int" || b.size()!=3 ||
       b[0].k!="var" || !b[0].type.empty() || !is(b[0].x,"0") ||
       b[1].k!="for" || b[1].body.size()!=1 ||
       b[2].k!="return" || !is(b[2].x,b[0].name))return false;
    const auto& buf=f.params.front().name;
    const auto& l=b[1];const auto& i=l.name;
    const auto& t=l.body[0];
    if(!bytes(buf)||!ident(i)||vars.count(i)||vars.count(b[0].name)||
       i==b[0].name||l.x.a.empty()||!range_to(l.x,l.x.a.back())||
       t.k!="+="||!is(t.x,b[0].name))return false;
    Word n;
    if(!literal(l.x.a.back(),n)||!n||n>Word(bytes(buf)/3))return false;
    const string base=buf+"["+i+"*3";
    if(t.y!=parse_expr(base+"]+256*"+base+"+1]+65536*"+base+"+2]"))return false;
    out="return rt_sum_le24("+::variable(buf)+","+to_string(n)+"L);\n";
    return true;
}

// Count exact byte matches. The induction variable cannot escape, and the
// accumulator starts at zero, so neither reassociation nor overflow is visible.
inline bool count(const F& f,string& out){
    const auto& b=f.body;
    if(f.type!="int" || b.size()!=3 || b[0].k!="var" || b[0].type!="" ||
       !is(b[0].x,"0") || b[1].k!="for" || b[2].k!="return" ||
       !is(b[2].x,b[0].name) || b[1].body.size()!=1)return false;
    const auto& l=b[1]; const auto& t=l.body[0];
    if(!ident(l.name)||vars.count(l.name)||vars.count(b[0].name)||b[0].name==l.name ||
        t.k!="if"||t.body.size()!=1||t.body[0].k!="+="||!is(t.body[0].x,b[0].name)||
        !is(t.body[0].y,"1") || !op(t.x,"=="))return false;
    const E &a=t.x.a[0], &key=t.x.a[1];
    if(!op(a,"[]")||!variable(a.a[0])||!is(a.a[1],l.name)||l.x.a.empty())return false;
    const E &stop=l.x.a.back();
    if(!range_to(l.x,stop)|| !scalar(stop))return false;
    int n=bytes(a.a[0].op);
    if(!n||vars.at(stop.op).lo<0||vars.at(stop.op).hi>n)return false;
    Word k;
    if(literal(key,k)){if(k>255)return false;}
    else if(!variable(key)||!vars.count(key.op)||vars.at(key.op).base!="u8"||
            !vars.at(key.op).dims.empty())return false;
    out="return rt_byte_tally("+expr(a.a[0])+","+expr(stop)+","+expr(key)+");\n";
    return true;
}
// Extract a forward byte-copy loop anywhere in a block. Its only live-out
// is the cursor. A side exit after writing a prefix is observable.
inline bool extract(const S& l,string& out){
    if(!call(l.x,"range",2)||!ident(l.name)||vars.count(l.name)||
       !builtin(mod->functions,"range"))return false;
    const auto& b=l.body;
    if(b.size()!=3 && b.size()!=4)return false;
    int j=int(b.size())-3;
    const auto& set=b[j+1]; const auto& inc=b[j+2];
    if(set.k!="="||!op(set.x,"[]")||!op(set.y,"[]")||
       !variable(set.x.a[0])||!variable(set.y.a[0])||!is(set.y.a[1],l.name)||
       !scalar(set.x.a[1])||inc.k!="+="||inc.x!=set.x.a[1]||!is(inc.y,"1"))return false;
    auto w=inc.x.op,d=set.x.a[0].op,a=set.y.a[0].op;
    int cap=bytes(d),n=bytes(a);
    if(!cap||!n||!writable.count(w)||!writable.count(d)||
       !(bytescan::guard(b[j],w+"<0 or "+w+">="+to_string(cap),"return","-1") ||
        (!j && bytescan::guard(b[j],w+"<0 or "+w+">="+to_string(cap)+" or "+l.name+"<0 or "+l.name+">="+to_string(n),"return","-1"))))return false;
    auto simple=[](const E& e){return scalar(e)||is(e,"0")||
        (op(e,"+")&&scalar(e.a[0])&&is(e.a[1],"1"));};
    const auto &first=l.x.a[1],&last=l.x.a[2];
    if(!simple(first)||!simple(last))return false;
    string limit=lit(n);
    if(j){
        const auto& test=b[0].x;
        if(!op(test,"or")||!op(test.a[1],">="))return false;
        const auto& end=test.a[1].a[1];
        if((!scalar(end)&&!is(end,to_string(n)))||end.op==w||
           !bytescan::guard(b[0],l.name+"<0 or "+l.name+">="+end.op,"return","-1"))return false;
        limit=expr(end);
    }
    auto lo=uniqueName(),hi=uniqueName(),cursor=expr(inc.x);
    // Keep original order for potentially trapping upper-bound expressions.
    out="{long "+lo+"="+expr(first)+";long "+hi+"="+expr(last)+";if("+lo+"<"+hi+"){\n";
    out+="if("+lo+"<0||"+hi+">"+lit(n)+"||"+hi+">"+limit+"){\n";
    // If an exceptional span is possible, replay the original checks exactly.
    out+="for(long "+::variable(l.name)+"="+lo+";"+::variable(l.name)+"<"+hi+";++"+::variable(l.name)+")";
    auto old=vars;bindVar(l.name,Type{});out+="{\n"+block(b)+"}\n";vars=move(old);
    out+="}else{if("+cursor+"<0||"+cursor+">="+lit(cap)+")return -1L;\n";
    out+=cursor+"=rt_push_bytes("+::variable(a)+","+lo+","+hi+","+::variable(d)+","+cursor+","+lit(cap)+");";
    out+="if("+cursor+"<0)return -1L;}}}\n";
    return true;
}
}
