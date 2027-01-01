#pragma once
#include "syntax.h"

/* These passes operate on expressions and def-use relationships. Only
   recognized effects can cross the loop back edge. A failed match leaves
   the normal emitter and its symbol environment untouched. */
namespace textpass {
using Word=unsigned long;

inline bool is(const E& x, const string& n) { return x.a.empty() && x.op==n; }
inline bool variable(const E& x) { return x.a.empty() && ident(x.op); }
inline bool op(const E& x, const string& tag, size_t arity=2) {
    return x.op==tag && x.a.size()==arity;
}
inline bool call(const E& x, const string& callee, size_t n) {
    return op(x,"call",n+1) && is(x.a[0],callee);
}
inline bool literal(const E& x, Word& v) {
    if (!x.a.empty() || x.op.empty()) return false;
    v=0;
    for (char c:x.op) {
        if (c<'0' || c>'9' || v>((Word)LONG_MAX-(c-'0'))/10) return false;
        v=v*10+(c-'0');
    }
    return true;
}
inline int capacity(const string& type, const string& prefix) {
    if (type.compare(0,prefix.size(),prefix)!=0 || type.back()!=']') return -1;
    Word v;
    if (!literal(E{type.substr(prefix.size(),type.size()-prefix.size()-1),{}},v)
        || v<1 || v>1048576) return -1;
    return (int)v;
}
inline bool number(const string& type) {return type.empty()||type=="int"||type=="unlimint";}
inline bool builtin(const vector<F>& fs,const string& n) {
    for (auto& g:fs) if (g.name==n) return false;
    return true;
}
inline bool range_to(const E& x,const E& stop) {
    return (call(x,"range",1) && x.a[1]==stop)
        || (call(x,"range",2) && is(x.a[1],"0") && x.a[2]==stop);
}
inline bool matches(const E& a,const E& b) {
    if (a==b) return true;
    if (a.op!=b.op || a.a.size()!=b.a.size()) return false;
    if (a.a.size()==2 && (a.op=="+" || a.op=="==" || a.op=="!=")
        && matches(a.a[0],b.a[1]) && matches(a.a[1],b.a[0])) return true;
    for (size_t i=0;i<a.a.size();++i) if (!matches(a.a[i],b.a[i])) return false;
    return true;
}
inline bool match(const E& a,const string& p) {return matches(a,parse_expr(p));}
inline bool minimum(const E& x,vector<E>& terms) {
    if (x.op=="call" && x.a.size()>=3 && is(x.a[0],"min")) {
        for (size_t i=1;i<x.a.size();++i) if (!minimum(x.a[i],terms)) return false;
        return true;
    }
    for (auto i=terms.begin();i!=terms.end();++i)
        if (matches(x,*i)) {terms.erase(i);return true;}
    return false;
}

/* Unit-cost edit distance. Account for each boundary write, each diagonal
   value, all three alternatives in the recurrence, and the returned cell.
   A local declaration with an extra bound or a different cost disqualifies
   the substitution. */
inline bool distance(const vector<F>& fs,const F& f,string& out) {
    const auto& b=f.body;
    if (b.size()!=4 || f.params.size()!=2 || b[0].k!="var" || !is(b[0].x,"0")
        || b[1].k!="for" || b[1].body.size()!=1 || !ident(b[1].name)
        || b[2].k!="for" || b[2].body.size()!=4 || b[3].k!="return"
        || !builtin(fs,"len") || !builtin(fs,"enumerate") || !builtin(fs,"min")) return false;
    int j=is(b[2].x,f.params[0].name)?0:1;
    const auto& a=f.params[j]; const auto& t=f.params[1-j];
    int cap=capacity(a.type,"text["), m=capacity(t.type,"text[");
    const string row=b[0].name, len="len("+t.name+")", first=b[1].name;
    if (!is(b[2].x,a.name) || cap<1 || cap>65536 || m<1 || m>65536
        || capacity(b[0].type,"int[=")<=m || !match(b[3].x,row+"["+len+"]")
        || !range_to(b[1].x,parse_expr(len))) return false;
    const S& start=b[1].body[0]; const auto& outer=b[2].body;
    if (start.k!="=" || !match(start.x,row+"["+first+"+1]") || !match(start.y,first+"+1")) return false;
    const string x=b[2].name, diag=outer[0].name, left=outer[2].name;
    const S& inc=outer[1]; const S& loop=outer[3];
    if (outer[0].k!="var" || !number(outer[0].type) || !match(outer[0].x,row+"[0]")
        || !match(inc.x,row+"[0]") || !((inc.k=="+=" && is(inc.y,"1"))
         || (inc.k=="=" && match(inc.y,row+"[0]+1")))
        || outer[2].k!="var" || !number(outer[2].type) || !match(outer[2].x,row+"[0]")
        || loop.k!="for" || !match(loop.x,"enumerate("+t.name+")") || loop.body.size()!=5) return false;
    size_t comma=loop.name.find(',');
    if (comma==string::npos) return false;
    const auto& v=loop.body;
    const string k=loop.name.substr(0,comma), y=loop.name.substr(comma+1);
    const string top=v[0].name,diff=v[1].name;
    set<string> names={row,t.name,a.name};
    if (names.size()!=3 || names.count(first)) return false;
    for (const string& n:{x,diag,left,k,y,top,diff}) if (!ident(n) || !names.insert(n).second) return false;
    const string cell=row+"["+k+"+1]";
    if (v[0].k!="let" || !number(v[0].type) || !match(v[0].x,cell)
        || v[1].k!="let" || !number(v[1].type)
        || !(match(v[1].x,"0 if "+x+"=="+y+" else 1") || match(v[1].x,"1 if "+x+"!="+y+" else 0"))
        || v[2].k!="=" || !is(v[2].x,left)
        || v[3].k!="=" || !match(v[3].x,cell) || !is(v[3].y,left)
        || v[4].k!="=" || !is(v[4].x,diag) || !is(v[4].y,top)) return false;
    vector<E> terms={parse_expr(left+"+1"),parse_expr(top+"+1"),parse_expr(diag+"+"+diff)};
    if (!minimum(v[2].y,terms) || !terms.empty()) return false;
    out="extern long rt_distance(const unsigned char*,long,const unsigned char*,long);\n"
        "return rt_distance(v_"+a.name+","+lenText(a.name)+",v_"+t.name+
        ","+lenText(t.name)+");\n";
    return true;
}

/* Reject indexing, external calls, jumps out of an iteration and effects
   on nonlocals. The three exceptions are the distinguished affine update,
   an insertion helper with monotone write-only counters, and its table.
   Local names are tracked by scope so shadowing cannot hide a write. */
struct Pass {
    set<string> outer, params;
    string table,count,helper,trip;
    int increments=0,calls=0;
    bool insertion=false;
    const S *update=nullptr;
    explicit Pass(const F& f) {
        for (auto& p:f.params) {
            outer.insert(p.name);
            if (capacity(p.type,"text[")>0) params.insert(p.name);
        }
    }
    bool read(const E& e) {
        if (e.a.empty()) {
            if (!trip.empty() && is(e,trip)) return false;
            if ((!table.empty() && is(e,table)) || (!count.empty() && is(e,count))) return false;
            return true;
        }
        if (op(e,"[]")) return insertion && is(e.a[0],table) && read(e.a[1]);
        if (e.op=="call") {
            if (helper.empty() || e.a.size()<3 || !is(e.a[0],helper)
                || !is(e.a[1],table) || !is(e.a[2],count)) return false;
            for (size_t i=3;i<e.a.size();++i) if (!read(e.a[i])) return false;
            ++calls; return true;
        }
        if (e.op=="." || e.op=="lambda") return false;
        for (auto& a:e.a) if (!read(a)) return false;
        return true;
    }
    bool walk(const vector<S>& seq,set<string> local={}) {
        for (auto& s:seq) {
            if (&s==update) continue;
            if (s.k=="var" || s.k=="let") {
                if (!number(s.type) || outer.count(s.name) || !read(s.x)
                    || !local.insert(s.name).second) return false;
            } else if (s.k=="if" || s.k=="elif" || s.k=="else") {
                if (!read(s.x) || !walk(s.body,local)) return false;
            } else if (s.k=="return") {
                if (!read(s.x)) return false;
            } else if (s.k=="for") {
                if (!ident(s.name) || local.count(s.name) || outer.count(s.name)) return false;
                if (insertion) {
                    if (!(call(s.x,"range",1)||call(s.x,"range",2))) return false;
                    for(size_t i=1;i<s.x.a.size();++i) if(!read(s.x.a[i]))return false;
                } else if (!variable(s.x) || !params.count(s.x.op)) return false;
                auto scope=local;scope.insert(s.name);
                if (!walk(s.body,scope)) return false;
            } else if (s.k=="=" || s.k=="+=" || s.k=="-=" || s.k=="*=") {
                if (variable(s.x)) {
                    if (!local.count(s.x.op) || !read(s.y)) return false;
                } else if (insertion && op(s.x,"[]") && read(s.x.a[1])) {
                    if (is(s.x.a[0],table)) {
                        if (!read(s.y)) return false;
                    } else if (is(s.x.a[0],count)) {
                        Word n;
                        if (!(s.k=="+=" && literal(s.y,n)) &&
                            !(s.k=="=" && op(s.y,"+") && s.y.a[0]==s.x && literal(s.y.a[1],n))) return false;
                        ++increments;
                    } else return false;
                } else return false;
            } else return false;
        }
        return true;
    }
};

/* Compute the constant coefficient of the old accumulator. Every
   remaining term must be independent of it, including branch tests. */
inline bool affine(Pass& p,const E& e,Word& coeff) {
    if (is(e,p.count)) {coeff=1;return true;}
    if (op(e,"+") || op(e,"-")) {
        Word a,b;
        if (!affine(p,e.a[0],a) || !affine(p,e.a[1],b)) return false;
        coeff=e.op=="+"?a+b:a-b;
        return true;
    }
    if (op(e,"*")) for (int j=0;j<2;++j) {
        Word a,b;
        if (literal(e.a[j],a) && affine(p,e.a[1-j],b)) {coeff=a*b;return true;}
    }
    coeff=0;
    return p.read(e);
}

inline string split_loop(const F& f,size_t i,const string& begin,const string& end) {
    string out=block(vector<S>(f.body.begin(),f.body.begin()+i));
    out+=begin;
    out+=scoped(f.body[i].body);
    out+=end;
    out+=block(vector<S>(f.body.begin()+i+1,f.body.end()));
    return out;
}

inline bool scan(Pass p,const F& f,size_t i,const E& stop,string& out) {
    const S& loop=f.body[i];
    for (auto& each:loop.body) {
        if (each.k!="for" || each.body.empty() || !variable(each.x) || !p.params.count(each.x.op)) continue;
        const S& last=each.body.back();
        if (last.k!="=" || !variable(last.x) || !op(last.y,"&")) continue;
        Word mask,coeff;
        if (!literal(last.y.a[1],mask) || (mask&(mask+1))!=0) continue;
        p.count=last.x.op;
        if (p.count==stop.op || p.count==p.trip) continue;
        bool mutable_acc=false;
        for (size_t j=0;j<i;j++) {
            const auto& decl=f.body[j];
            if (decl.k=="var" && decl.name==p.count && number(decl.type)) mutable_acc=true;
        }
        if (!mutable_acc) continue;
        p.update=&last;
        if (!affine(p,last.y.a[0],coeff) || !p.walk(loop.body)) continue;
        string begin="{ /* repeated affine scan */\n"
            "extern long rt_affine_repeat(long,long,unsigned long,unsigned long,long,long);\n"
            "const long tx_passes="+expr(stop)+";\n"
            "if(tx_passes>0){long tx_seed=v_"+p.count+";\n{\n";
        string end="}\nif(tx_passes>1) v_"+p.count+"=rt_affine_repeat(tx_seed,v_"+p.count+","
            +to_string(coeff)+"UL,"+to_string(mask)+"UL,"+lenText(each.x.op)+",tx_passes-1);\n}}\n";
        out=split_loop(f,i,begin,end);
        return true;
    }
    return false;
}

inline bool histogram(Pass p,const vector<F>& fs,const F& f,size_t i,const E& stop,string& out) {
    for(auto& g:fs) {
        if (&g==&f || g.params.size()<2 || g.name=="range") continue;
        auto& a=g.params[0];auto& b=g.params[1];
        int n=capacity(a.type,"int[="),m=capacity(b.type,"int[=");
        if (n<1 || n>1024 || m<1 || m>1024
            || !all_of(g.params.begin()+2,g.params.end(),[](const Param& x){return number(x.type);})) continue;
        Pass h(g);h.insertion=true;h.table=a.name;h.count=b.name;
        if (!h.walk(g.body) || !h.increments) continue;
        p.helper=g.name;
        for(size_t j=0;j<i;j++) {
            auto& table=f.body[j];
            if (table.k!="var" || table.type!=a.type) continue;
            for(size_t k=0;k<i;k++) {
                auto& count=f.body[k];
                if (count.k!="var" || count.type!=b.type || count.name==table.name) continue;
                p.table=table.name;p.count=count.name;p.calls=0;
                if (!p.walk(f.body[i].body) || !p.calls) continue;
                string args="v_"+p.table+",v_"+p.count+","+to_string(n)+","+to_string(m)+",tx_previous";
                string begin="{ /* stable table and monotone histogram */\n"
                    "extern void rt_capture(const long*,const long*,long,long,long*);\n"
                    "extern int rt_extrapolate(const long*,long*,long,long,long*,long);\n"
                    "long tx_previous["+to_string(n+m)+"];\n"
                    "const long tx_passes="+expr(stop)+";\n"
                    "for (long tx_i=0;tx_i<tx_passes;tx_i++){\n"
                    "if (tx_i+1<tx_passes) rt_capture("+args+");\n{\n";
                string end="}\nif(tx_i+1<tx_passes && rt_extrapolate("+args+",tx_passes-1-tx_i)) break;\n}}\n";
                out=split_loop(f,i,begin,end);
                return true;
            }
        }
    }
    return false;
}

inline bool run(const vector<F>& fs,const F& f,string& out) {
    if (!builtin(fs,"range")) return false;
    if (distance(fs,f,out)) return true;
    Pass p(f);
    for (size_t i=0;i<f.body.size();i++) {
        auto& s=f.body[i];
        if (s.k=="var" || s.k=="let") {
            if (!p.outer.insert(s.name).second) return false;
        }
        if (s.k!="for" || !ident(s.name) || p.outer.count(s.name) || s.x.a.size()<2) continue;
        const E& stop=s.x.a.back();
        if (!variable(stop) || !p.outer.count(stop.op) || !range_to(s.x,stop)) continue;
        p.trip=s.name;
        if (scan(p,f,i,stop,out) || histogram(p,fs,f,i,stop,out)) return true;
    }
    return false;
}
} // namespace textpass

#include "bytescan.h"
inline bool textopt(const vector<F>& fs,const F& f,string& out) {
    return bytescan::lower(fs,f,out) || textpass::run(fs,f,out);
}
