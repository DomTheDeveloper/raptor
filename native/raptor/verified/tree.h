#pragma once
/* Recognize a complete local tree fold with a single escaping scalar.
 * Match all stores and reads, including temporary names and index ranges.
 * Only literal scaling and nonnegative affine forms are accepted. */
namespace tree_reduce {
struct Form { long x, y, c, high; };
static bool atom(const E& e, const E& first, const E& second, long firstMax,
                 long secondMax, long m, Form& out) {
    long v;
    if (number(e,v)) {
        if(v<0) return false;
        out={0,0,v%m,v};return true;
    }
    if(e==first){out={1%m,0,0,firstMax};return true;}
    if(e==second){out={0,1%m,0,secondMax};return true;}
    if(e.a.size()!=2 || (e.op!="+" && e.op!="*"))return false;
    Form a,b;
    if(e.op=="+"){
        if(!atom(e.a[0],first,second,firstMax,secondMax,m,a) ||
           !atom(e.a[1],first,second,firstMax,secondMax,m,b) ||
           __builtin_add_overflow(a.high,b.high,&out.high))return false;
        out.x=(a.x+b.x)%m;out.y=(a.y+b.y)%m;out.c=(a.c+b.c)%m;
    }else{
        int scalar=number(e.a[0],v)?0:1;
        if(!number(e.a[scalar],v)||v<0||
           !atom(e.a[1-scalar],first,second,firstMax,secondMax,m,a)||
           __builtin_mul_overflow(a.high,v,&out.high))return false;
        v%=m;
        out.x=a.x*v%m;out.y=a.y*v%m;out.c=a.c*v%m;
    }
    return true;
}
static bool scalar(const string& t){return t.empty()||t=="int"||t=="unlimint";}
static bool parameter(const Param& p, long lo, long hi, long& upper) {
    Type t=typeOf(p.type);
    if(t.base!="int"||!t.dims.empty()||t.lo<lo||t.hi>hi)return false;
    string bounds=to_string(t.lo)+".."+to_string(t.hi);
    if(p.type!="int["+bounds+"]"&&p.type!="int{"+bounds+"}")return false;
    upper=t.hi;return true;
}
}
static bool treeFold(const F& f, string& out) {
    using namespace tree_reduce;
    const auto& body=f.body;
    if(!scalar(f.type)||f.params.size()!=2||body.size()!=4)return false;
    auto& arena=body[0];auto& total=body[1];auto& loop=body[2];auto& result=body[3];
    if(arena.k!="var"||total.k!="var"||loop.k!="for"||result.k!="return"||
       arena.x!=parse_expr("0")||!scalar(total.type)||loop.body.size()!=4||
       result.x!=E{total.name,{}}||!callof(loop.x,"range",1))return false;
    Type array=typeOf(arena.type);
    if(array.dims.size()!=1||arena.type!="int[="+to_string(array.dims[0])+"]")return false;
    long start;
    if(!number(total.x,start)||start<0||start>INT_MAX)return false;
    auto& fill=loop.body[0];auto& index=loop.body[1];auto& fold=loop.body[2];auto& add=loop.body[3];
    if(fill.k!="for"||fill.body.size()!=1||index.k!="var"||!scalar(index.type)||
       fold.k!="while"||fold.body.size()!=2||add.k!="+="||add.x!=E{total.name,{}}||
       index.x.a.size()||loop.x.a[1].a.size())return false;
    const string &n=index.x.op, &rounds=loop.x.a[1].op, &i=index.name, &j=fill.name,
                 &r=loop.name,&a=arena.name;
    set<string> names={a,total.name,n,rounds,i,j,r};
    if(names.size()!=7)return false;
    for(auto& name:names)
        if(!ident(name)||name=="true"||name=="false"||name=="range"||mod->constants.count(name))return false;
    int ix=f.params[0].name==n?0:1;
    long maxN,maxR;
    if(f.params[ix].name!=n||f.params[1-ix].name!=rounds||
       !parameter(f.params[ix],1,(array.dims[0]-1)/2,maxN)||
       !parameter(f.params[1-ix],0,INT_MAX,maxR))return false;
    const auto &leaf=fill.body[0], &dec=fold.body[0], &parent=fold.body[1];
    if(fill.x!=parse_expr("range("+n+"+1)")||leaf.k!="="||leaf.x!=parse_expr(a+"["+n+"+"+j+"]")||
       fold.x!=parse_expr(i+">0")||dec.k!="-="||dec.x!=E{i,{}}||dec.y!=parse_expr("1")||
       parent.k!="="||parent.x!=parse_expr(a+"["+i+"]")||add.y!=parse_expr(a+"[0]"))return false;
    auto& expr=parent.y;
    long m;
    if(expr.op!="%"||expr.a.size()!=2||!number(expr.a[1],m)||m<1||m>INT_MAX)return false;
    Form leaves,branches;
    if(!atom(leaf.y,E{j,{}},E{r,{}},maxN,max(0L,maxR-1),m,leaves))return false;
    long high=max(leaves.high,m-1);
    string child=a+"[2*"+i+"+";
    if(!atom(expr.a[0],parse_expr(child+"1]"),parse_expr(child+"2]"),high,high,m,branches))return false;
    out="extern long rt_tree(long,long,long,long,long,long,long,long,long,long);return rt_tree("+
        variable(n)+","+variable(rounds);
    for(long value:{m,branches.x,branches.y,branches.c,leaves.x,leaves.y,leaves.c,start})
        out+=","+lit(value);
    out+=");";return true;
}
