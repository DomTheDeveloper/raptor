#pragma once
/* Recognize a zero-padded copy followed by a bounded chain of prefix
   reversals. Require an isolated local buffer, unmodified loop bounds
   and exactly the three writes of a swap. All pattern bindings come
   from the parsed declarations. */
static bool reverseOpt(const F& f,string& out) {
    const auto& body=f.body;
    if(body.size()!=4 || body[0].k!="var" || body[0].x!=E{"0",{}}
       || body[3].k!="return" || lookup("range")) return false;
    auto match=[](const E& e,const string& pattern){ return e==parse_expr(pattern); };
    auto scalar=[](const S& d){return (d.k=="let" || d.k=="var") &&
        (d.type.empty() || d.type=="int" || d.type=="unlimint");};
    auto range_end=[](const S& s)->const E* {
        if(s.k!="for" || !ident(s.name))return nullptr;
        if(!callof(s.x,"range",1) && !(callof(s.x,"range",2) && s.x.a[1]==E{"0",{}})) return nullptr;
        return &s.x.a.back();
    };
    auto bounded=[](const E& e,long maxval){
        long val;
        if(number(e,val))return val>=0 && val<=maxval;
        if(!e.a.empty() || !vars.count(e.op))return false;
        const auto& t=vars.at(e.op);
        return t.base=="int" && t.dims.empty() && t.lo>=0 && t.hi<=maxval;
    };
    int size=0;
    for(int n:{1,2,4,8})if(body[0].type=="int[="+to_string(n)+"]")size=n;
    if(!size)return false;
    const auto& copy=body[1];const auto& chain=body[2];
    const E *n=range_end(copy), *limit=range_end(chain);
    if(!n || !limit || !bounded(*n,size) || !bounded(*limit,LONG_MAX)
        || copy.body.size()!=1 || chain.body.size()!=3) return false;
    auto& row=body[0].name;
    const auto& put=copy.body[0];
    if(put.k!="=" || !match(put.x,row+"["+copy.name+"]") || put.y.op!="[]"
       || put.y.a.size()!=2 || !put.y.a[0].a.empty() || put.y.a[1]!=E{copy.name,{}})return false;
    const auto& src=put.y.a[0].op;
    if(!vars.count(src) || vars.at(src).base!="int" || vars.at(src).dims!=vector<long>{size})return false;
    const auto& lead=chain.body[0];const auto& stop=chain.body[1];const auto& swap=chain.body[2];
    const string mask=to_string(size-1), index=lead.name, j=swap.name;
    const E *half=range_end(swap);
    if(!scalar(lead) || !match(lead.x,row+"[0]&"+mask)
       || stop.k!="if" || !(match(stop.x,index+"==0") || match(stop.x,"0=="+index))
       || stop.body.size()!=1 || stop.body[0].k!="return" || !match(stop.body[0].x,chain.name)
       || !half || !(match(*half,"("+index+"+1)/2") || match(*half,"(1+"+index+")/2"))
       || swap.body.size()!=4)return false;
    const auto& s=swap.body;const string tail=s[0].name,tmp=s[1].name;
    set<string> bound;
    if(copy.name==row || vars.count(copy.name) || mod->constants.count(copy.name))return false;
    for(auto& name:{row,chain.name,index,j,tail,tmp})
        if(vars.count(name) || mod->constants.count(name) || !bound.insert(name).second)return false;
    const string a=row+"["+j+"]", b=row+"["+tail+"]";
    if(!scalar(s[0]) || !(match(s[0].x,"("+index+"-"+j+")&"+mask) || match(s[0].x,index+"-"+j))
       || !scalar(s[1]) || !match(s[1].x,a)
       || s[2].k!="=" || !match(s[2].x,a) || !match(s[2].y,b)
       || s[3].k!="=" || !match(s[3].x,b) || !match(s[3].y,tmp))return false;
    const E& last=body.back().x;
    if(last.op!="?:" || last.a.size()!=3 || !(match(last.a[0],row+"[0]==0")
       || match(last.a[0],"0=="+row+"[0]")) || last.a[1]!=*limit)return false;
    long failure=0;
    if(!number(last.a[2],failure))return false;
    out="extern long rt_reverse(const long*,long,long,long);\n"
        "long tx_turns=rt_reverse("+variable(src)+","+expr(*n)+","+mask+"L,"+expr(*limit)+");\n";
    out+=failure==-1?"return tx_turns;\n":"return tx_turns<0?"+lit(failure)+":tx_turns;\n";
    return true;
}
