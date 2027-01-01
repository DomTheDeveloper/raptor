#pragma once
#if __has_include("lanes.h")
#include "lanes.h"
#else
static bool lanes(const S&,string&){return false;}
#endif
// Fold polynomial reductions over triangular iteration domains.
static bool triangle(const F& f,string& out){
    const auto& b=f.body;
    if(b.size()!=3||f.params.size()!=1)return false;
    auto& z=b[0];string t=z.k=="="?z.x.op:z.name;
    if((z.k!="="&&z.k!="var")||!ident(t)||!(z.k=="="?z.y:z.x).a.empty()||(z.k=="="?z.y:z.x).op!="0")return false;
    const auto &l=b[1];
    string n=f.params[0].name;
    Type ty=typeOf(f.params[0].type);
    if(ty.lo<0||ty.hi>100000||l.k!="for"||l.x!=parse_expr("range("+n+")")||l.body.size()!=1)return false;
    const S& r=l.body[0];
    if(r.k!="for"||r.x!=parse_expr("range("+l.name+")")||r.body.size()!=1||set<string>{t,n,l.name,r.name}.size()!=4)return false;
    auto& op=r.body[0];
    if(op.k!="+="||op.x!=parse_expr(t)||b.back().k!="return"||b.back().x!=op.x)return false;
    auto& v=op.y;
    if(v.op!="*"||v.a[0]!=v.a[1]||(v.a[0]!=parse_expr(l.name+"-"+r.name)&&v.a[0]!=parse_expr(r.name+"-"+l.name)))return false;
    out="unsigned long q="+variable(n)+"*"+variable(n)+"; return (long)(((unsigned __int128)q*(q-1))/12);";
    return true;
}
static bool product(const F& f){
    if(f.params.size()!=1||f.params[0].type!="int"||f.body.size()!=3)return false;
    auto& b=f.body;string n=f.params[0].name;
    if(b[0].k!="require"||b[0].x!=parse_expr(n+">=0")||b[1].k!="if"||b[1].body.size()!=1||
       b[1].x!=parse_expr(n+"==0")||b[1].body[0].k!="return"||b[1].body[0].x!=parse_expr("1")||b[2].k!="return")return false;
    return b[2].x==parse_expr(n+"*"+f.name+"("+n+"-1)")||b[2].x==parse_expr(f.name+"("+n+"-1)*"+n);
}
// Compose scalar closures into a filter/map polynomial. Free variables must
// resolve to the original offset or a literal. No user code is run here.
static bool pipeline(const F& f,string& out){
    if(f.params.size()!=2||f.params[0].type!="int[]"||f.params[1].type!="int"||f.body.size()!=3)return false;
    auto& p=f.body[0];auto& q=f.body[1];auto& r=f.body[2];
    if(p.k!="let"||q.k!="let"||r.k!="return"||p.x.op!="call"||p.x.a.size()!=2||
       p.x.a[1]!=E{f.params[1].name,{}}||!callof(q.x,"compose",2)||q.x.a[2]!=E{p.name,{}}||
       r.x.op!="call"||r.x.a.size()!=3||r.x.a[1]!=E{f.params[0].name,{}}||r.x.a[2]!=E{q.name,{}})return false;
    auto plus=lookup(p.x.a[0].op), power=lookup(q.x.a[1].op),fold=lookup(r.x.a[0].op);
    if(!plus||!power||!fold||plus->params.size()!=1||power->params.size()!=1||fold->params.size()!=2)return false;
    for(auto fun:{plus,power,fold})if(fun->body.size()!=1||fun->body[0].k!="return")return false;
    auto& fn=plus->body[0].x;string var=plus->params[0].name;
    if(fn.op!="lambda"||fn.a[0].op==var||fn.a[1]!=parse_expr(fn.a[0].op+"+"+var))return false;
    string x=power->params[0].name;
    auto& powerExpr=power->body[0].x;
    int degree=powerExpr==parse_expr(x+"*"+x)?2:powerExpr==parse_expr(x)?1:powerExpr==parse_expr("1")?0:-1;
    if(degree<0)return false;
    auto& sum=fold->body[0].x;
    auto method=[](const E& a,string n,size_t count){
        return a.op=="call"&&a.a.size()==count+1&&a.a[0].op=="."&&a.a[0].a[1].op==n;
    };
    if(!method(sum,"sum",0))return false;
    auto& mapOp=sum.a[0].a[0];
    if(!method(mapOp,"map",1)||mapOp.a[1]!=E{fold->params[1].name,{}})return false;
    auto& filter=mapOp.a[0].a[0];
    if(!method(filter,"filter",1)||filter.a[0].a[0]!=parse_expr(fold->params[0].name+".iter()"))return false;
    auto& pred=filter.a[1];long threshold;
    if(pred.op!="lambda"||pred.a[1].op!=">"||pred.a[1].a[0]!=pred.a[0]||!number(pred.a[1].a[1],threshold))return false;
    out="return rt_fold(argv[1],argv[2],"+lit(threshold)+","+to_string(degree)+");";
    return true;
}
static bool minScan(const F& f,string& out){
    auto &b=f.body;
    if(b.size()!=4||f.params.size()!=3||b[0].k!="var"||b[1].k!="var"||b[2].k!="for"||b[3].k!="return")return false;
    string best=b[0].name,idx=b[1].name,n=f.params[2].name,i=b[2].name;
    long bound;
    if(!number(b[0].x,bound)||b[1].x!=parse_expr("0")||b[3].x!=parse_expr(idx)||b[2].x!=parse_expr("range("+n+")"))return false;
    if(b[2].body.size()!=1)return false;
    auto& c=b[2].body[0];
    if(c.k!="if"||c.body.size()!=2)return false;
    for(int swap=0;swap<2;swap++){
        string vals=f.params[swap].name,used=f.params[1-swap].name;
        auto a=typeOf(f.params[swap].type),m=typeOf(f.params[1-swap].type),length=typeOf(f.params[2].type);
        if(a.base!="int"||m.base!="int"||a.dims.size()!=1||m.dims!=a.dims||length.hi>a.dims[0]||length.lo<0)continue;
        string at=vals+"["+i+"]";
        if(c.x!=parse_expr(used+"["+i+"]==0 and "+at+"<"+best))continue;
        auto u=c.body[0],v=c.body[1];if(u.x==parse_expr(best))std::swap(u,v);
        if(u.k=="="&&u.x==parse_expr(idx)&&u.y==parse_expr(i)&&v.k=="="&&v.x==parse_expr(best)&&v.y==parse_expr(at)){
            out="extern long rt_argmin(const long*,const long*,long,long);return rt_argmin("+variable(vals)+","+variable(used)+","+variable(n)+","+lit(bound)+");";
            return true;
        }
    }
    return false;
}
static bool denseDot(const S& s,string& out){
    if(s.body.size()!=1||!callof(s.x,"range",1)||!vars.count(s.x.a[1].op))return false;
    auto& add=s.body[0];
    if(add.k!="+="||!writable.count(add.x.op)||add.y.op!="*")return false;
    string rows[2];int slot=0;
    const Type& len=vars.at(s.x.a[1].op);
    if(guardWords&&(!len.known||writable.count(s.x.a[1].op)||vars.at(add.x.op).base!="int"))return false;
    if(len.lo<0||len.hi>262144||s.x.a[1]==add.x)return false;
    for(auto &a:add.y.a){
        if(a.op!="[]"||a.a[0].op!="[]"||a.a[1]!=E{s.name,{}})return false;
        const auto& row=a.a[0];auto& id=row.a[0].op;auto& index=row.a[1].op;
        if(!vars.count(id)||!vars.count(index)||index==add.x.op||index==s.name)return false;
        auto& t=vars.at(id);auto& i=vars.at(index);
        if(guardWords&&(!i.known||writable.count(index)))return false;
        if(t.base!="u8"||t.dims.size()!=2||len.hi>t.dims[1]||i.lo<0||i.hi>=t.dims[0])return false;
        rows[slot++]=variable(id)+"["+variable(index)+"]";
    }
    string sum="rt_dot("+rows[0]+","+rows[1]+","+expr(s.x.a[1])+")";
    string dest=expr(add.x);
    out="{extern long rt_dot(const unsigned char*,const unsigned char*,long);"+dest+
         (guardWords?"=r_add("+dest+","+sum+")":"+=" +sum)+";}\n";
    return true;
}
#if __has_include("tree.h")
#include "tree.h"
#else
static bool treeFold(const F&,string&){return false;}
#endif
#if __has_include("orbit.h")
#include "orbit.h"
#else
static bool orbitOpt(const S&,string&){return false;}
#endif
#include "rows.h"
static bool optloop(const S& s,string& out){
    return rowGroup(s,out)||denseDot(s,out)||orbitOpt(s,out)||lanes(s,out);
}

