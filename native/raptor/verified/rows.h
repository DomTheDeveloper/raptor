#pragma once
// Move a family of read-only dots ahead of a scalar reduction. Only the
// independent inner products are reordered. Accumulation remains ordered.
static bool rowGroup(const S& s,string& out){
    if(!callof(s.x,"range",1)||s.body.size()!=3||vars.count(s.name))return false;
    const S &z=s.body[0],&loop=s.body[1],&use=s.body[2];
    if(z.k!="var"||z.x!=E{"0",{}}||(!z.type.empty()&&z.type!="int")||
       loop.k!="for"||!callof(loop.x,"range",1)||loop.body.size()!=1)return false;
    const auto& op=loop.body[0];
    if(op.k!="+="||op.x!=E{z.name,{}}||op.y.op!="*"||use.k!="="||!writable.count(use.x.op)||
       !vars.at(use.x.op).dims.empty()||use.x==s.x.a[1]||use.x==loop.x.a[1])return false;
    if(vars.count(z.name)||s.name==z.name||vars.count(loop.name)||loop.name==z.name||loop.name==s.name)return false;
    // A suffix with an opaque call or indirect assignment could modify rows.
    auto simple=[](auto& self,const E& e)->bool{
        if(e.op=="[]"||e.op=="call")return false;
        for(auto& t:e.a)if(!self(self,t))return false;
        return true;
    };
    if(!simple(simple,use.y)||!vars.count(s.x.a[1].op)||!vars.count(loop.x.a[1].op))return false;
    Type rows=vars.at(s.x.a[1].op),cols=vars.at(loop.x.a[1].op);
    if(!rows.known||!cols.known||writable.count(s.x.a[1].op)||writable.count(loop.x.a[1].op)||rows.lo<0||rows.hi>4096||rows.hi<1||cols.lo<0||cols.hi>262144)return false;
    string left,right;long stride=0;
    for(auto& term:op.y.a){
        if(term.op!="[]"||term.a[0].op!="[]"||term.a[1]!=E{loop.name,{}})return false;
        auto& row=term.a[0];string a=row.a[0].op,i=row.a[1].op;
        if(!vars.count(a))return false;
        auto& t=vars.at(a);
        if(t.base!="u8"||t.dims.size()!=2||cols.hi>t.dims[1])return false;
        if(i==s.name){
            if(rows.hi>t.dims[0])return false;
            right=variable(a);stride=t.dims[1];
        }else{
            if(!vars.count(i)||(guardWords&&!vars.at(i).known)||writable.count(i)||vars.at(i).lo<0||vars.at(i).hi>=t.dims[0])return false;
            left=variable(a)+"["+variable(i)+"]";
        }
    }
    if(left.empty()||right.empty())return false;
    string buf=uniqueName(),length=expr(s.x.a[1]),j=variable(s.name);
    bindVar(s.name,Type{});bindVar(z.name,Type{});
    string init="{extern void rt_dot_rows(const unsigned char*,const unsigned char*,long,long,long,long*); long "+buf+"["+to_string(rows.hi)+"];"
        "rt_dot_rows("+left+",(const unsigned char*)"+right+","+lit(stride)+","+length+","+expr(loop.x.a[1])+","+buf+");";
    out=init+"for(long "+j+"=0;"+j+"<"+length+"; ++"+j+"){ long "+variable(z.name)+"="+buf+"["+j+"];"+block({use})+"}}\n";
    // Fold successive nonnegative modular recurrences in a wider word.
    // Only omit intermediate remainders when the entire group fits.
    const auto& e=use.y;
    long base,prime;
    if(e.op=="%" && e.a.size()==2 && number(e.a[1],prime) && prime>0 &&
       e.a[0].op=="+" && e.a[0].a.size()==2 && e.a[0].a[1]==E{z.name,{}} &&
       e.a[0].a[0].op=="*" && e.a[0].a[0].a[0]==use.x &&
       number(e.a[0].a[0].a[1],base) && base>0 && vars.at(use.x.op).base!="u8"){
        long worst=prime-1,add=cols.hi*65025L;
        int group=0;
        while(group<8 && worst <= (LONG_MAX-add)/base){worst=worst*base+add;++group;}
        if(group>1){
            string acc=variable(use.x.op),val=acc;
            for(int t=0;t<group;t++)val="("+val+"*"+lit(base)+"+"+buf+"["+j+"+"+to_string(t)+"])";
            out=init+"long "+j+"=0; if((unsigned long)"+acc+"<"+lit(prime)+")"
                "for(;"+j+"+"+to_string(group)+"<="+length+";"+j+"+="+to_string(group)+"){"
                +acc+"="+val+"%"+lit(prime)+";} for(;"+j+"<"+length+"; ++"+j+"){long "
                +variable(z.name)+"="+buf+"["+j+"];"+block({use})+"}}\n";
        }
    }
    vars.erase(s.name);vars.erase(z.name);return true;
}
