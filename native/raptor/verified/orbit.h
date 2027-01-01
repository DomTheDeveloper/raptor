#pragma once
// Pack eight independent one-bit results of a quadratic orbit. Eligibility
// depends on the complete pure recurrence and an independent scalar prelude.
namespace orbit_reduce {
static bool scalar(const Type& t){
    return (t.base=="int"||t.base=="unlimint")&&t.dims.empty();
}
static bool plain(const string& t){
    return t.empty()||t=="int"||t=="unlimint";
}
static bool bin(const E& e,const char* op){return e.op==op&&e.a.size()==2;}
static bool constant(const E& e,long& value){
    if(number(e,value))return true;
    if(e.a.empty()){
        auto it=mod->constants.find(e.op);
        return it!=mod->constants.end()&&number(it->second,value);
    }
    if(!bin(e,"*")&&!bin(e,"+")&&!bin(e,"-"))return false;
    long l,r;
    if(!constant(e.a[0],l)||!constant(e.a[1],r))return false;
    if(e.op=="*")return !__builtin_mul_overflow(l,r,&value);
    if(e.op=="+")return !__builtin_add_overflow(l,r,&value);
    return !__builtin_sub_overflow(l,r,&value);
}
static bool safe(const E& e,const set<string>& visible){
    if(e.a.empty())return visible.count(e.op)||mod->constants.count(e.op)||numeral(e.op);
    if(e.op=="-"&&e.a.size()==1)return safe(e.a[0],visible);
    return (bin(e,"+")||bin(e,"-")||bin(e,"*")||bin(e,"/")||bin(e,"%"))&&
          safe(e.a[0],visible)&&safe(e.a[1],visible);
}
static bool update(const E& e,const string& param,const E& num,long& scale){
    if(!bin(e,"+"))return false;
    for(int i=0;i<2;++i){
        const auto& q=e.a[i];
        if(e.a[1-i]==E{param,{}}&&bin(q,"/")&&q.a[0]==num&&constant(q.a[1],scale))
            return scale>0&&!(scale&(scale-1));
    }
    return false;
}
struct Plan{long threshold;unsigned shift;bool invert;};
static bool recognize(const F& f,Plan& plan){
    if(f.params.size()!=3||f.body.size()!=4||!plain(f.type))return false;
    for(auto& p:f.params)if(!plain(p.type))return false;
    auto& x=f.body[0];auto& y=f.body[1];auto& loop=f.body[2];auto& final=f.body[3];
    if(x.k!="var"||y.k!="var"||!plain(x.type)||!plain(y.type)||x.x!=parse_expr("0")||
       y.x!=x.x||loop.k!="for"||loop.body.size()!=4||final.k!="return")return false;
    const auto& real=f.params[0].name;const auto& imag=f.params[1].name;
    const auto& steps=f.params[2].name;
    if(loop.x!=parse_expr("range("+steps+")"))return false;
    auto& next=loop.body[0];auto& sy=loop.body[1];auto& sx=loop.body[2];auto& stop=loop.body[3];
    const string &a=x.name,&b=y.name;
    set<string> names={a,b,next.name,loop.name,real,imag,steps};
    if(names.size()!=7)return false;
    for(auto& n:names)if(!ident(n)||mod->constants.count(n)||n=="true"||n=="false"||n=="range")return false;
    if(next.k!="let"||!plain(next.type)||sy.k!="="||sy.x!=E{b,{}}||sx.k!="="||
       sx.x!=E{a,{}}||sx.y!=E{next.name,{}}||stop.k!="if"||stop.body.size()!=1||
       stop.body[0].k!="return"||!bin(stop.x,">"))return false;
    long scale,scaleY;
    if(!update(next.x,real,parse_expr(a+"*"+a+"-"+b+"*"+b),scale))return false;
    if(!update(sy.y,imag,parse_expr("2*"+a+"*"+b),scaleY) &&
       !update(sy.y,imag,parse_expr("2*("+a+"*"+b+")"),scaleY)&&
       !update(sy.y,imag,parse_expr(a+"*"+b+"*2"),scaleY))return false;
    if(scaleY!=scale||stop.x.a[0]!=parse_expr(a+"*"+a+"+"+b+"*"+b)||
       !constant(stop.x.a[1],plan.threshold))return false;
    long onStop,onEnd;
    if(!number(stop.body[0].x,onStop)||!number(final.x,onEnd)||onStop<0||onStop>1||
       onEnd!=1-onStop)return false;
    plan.invert=onStop!=0;
    plan.shift=(unsigned)__builtin_ctzl((unsigned long)scale);
    return true;
}
}
static bool orbitOpt(const S& s,string& out){
    using namespace orbit_reduce;
    if(s.k!="for"||s.x!=parse_expr("range(8)")||s.body.empty()||!ident(s.name)||
       vars.count(s.name)||mod->constants.count(s.name))return false;
    auto& op=s.body.back();const string& target=op.x.op;
    if(op.k!="="||!op.x.a.empty()||!writable.count(target)||!vars.count(target)||
       !scalar(vars.at(target))||vars.at(target).lo!=LONG_MIN||vars.at(target).hi!=LONG_MAX||
       !bin(op.y,"+")||op.y.a[0]!=parse_expr("2*"+target))return false;
    const auto& call=op.y.a[1];
    if(call.op!="call"||call.a.size()!=4||!call.a[0].a.empty())return false;
    const auto* f=lookup(call.a[0].op);
    Plan plan;
    if(!f||f==&mod->functions.back()||!recognize(*f,plan))return false;
    auto& bound=call.a[3];
    if(!bound.a.empty()||bound.op==target||!vars.count(bound.op)||!scalar(vars.at(bound.op)))return false;
    set<string> names={s.name};
    for(auto& item:vars)if(item.first!=target&&scalar(item.second))names.insert(item.first);
    vector<S> intro(s.body.begin(),s.body.end()-1);
    for(auto& def:intro){
        if(def.k!="let"||!plain(def.type)||!ident(def.name)||vars.count(def.name)||
           mod->constants.count(def.name)||!safe(def.x,names)||!names.insert(def.name).second)return false;
    }
    if(!safe(call.a[1],names)||!safe(call.a[2],names))return false;
    auto saved=vars;auto writes=writable;
    Type lane;lane.lo=0;lane.hi=7;
    bindVar(s.name,lane);
    string i=variable(s.name),x=uniqueName(),y=uniqueName(),packed=variable(target);
    string pre=block(intro),a=expr(call.a[1]),b=expr(call.a[2]);
    vars=move(saved);writable=move(writes);
    // For a live lane a²+b² <= threshold. Hence |a²-b²| and |2ab| are
    // bounded by threshold. Keep both next coordinates in [-INT_MAX,INT_MAX]
    // so every intervening square and sum fits a signed word. Ineligible
    // points restart in the scalar loop before committing any output.
    if(guardWords){
        if(plan.threshold<0 || plan.shift>62 || (plan.threshold>>plan.shift)>INT_MAX)return false;
        long room=INT_MAX-(plan.threshold>>plan.shift);
        string fits=uniqueName(),limit=lit(room);
        string lower=expr(bound);
        out="{extern long rt_orbit(const long*,const long*,long,unsigned,long);\n"
            "long "+x+"[8],"+y+"[8];int "+fits+"=1;for(long "+i+"=0;"+i+"<8;++"+i+"){\n"+pre+
            x+"["+i+"]="+a+";"+y+"["+i+"]="+b+";"+
            fits+"&=("+x+"["+i+"]>=-"+limit+"&&"+x+"["+i+"]<="+limit+
                   "&&"+y+"["+i+"]>=-"+limit+"&&"+y+"["+i+"]<="+limit+");}\n"+
            "if("+fits+"){"+packed+"=r_add(r_mul("+packed+",256L),(rt_orbit("+
             x+","+y+","+lower+","+to_string(plan.shift)+"U,"+lit(plan.threshold)+")"+
             (plan.invert?"^255L":"")+"));}else for(long "+i+"=0;"+i+"<8;++"+i+"){"+
             packed+"=r_add(r_mul("+packed+",2L),fn_"+f->name+"("+x+"["+i+"],"+y+"["+i+"],"+lower+"));}}\n";
        return true;
    }
    out="{extern long rt_orbit(const long*,const long*,long,unsigned,long);\n"
        "long "+x+"[8],"+y+"[8];\nfor(long "+i+"=0;"+i+"<8;++"+i+"){\n"+pre+
        x+"["+i+"]="+a+";"+y+"["+i+"]="+b+";}\n"+
        packed+"=(long)((unsigned long)"+packed+"*256UL + (unsigned long)(rt_orbit("+
        x+","+y+","+expr(bound)+","+to_string(plan.shift)+"U,"+lit(plan.threshold)+")"+
        (plan.invert?"^255L":"")+"));}\n";
    return true;
}
