#pragma once
// A producer writes a private span once, at index i, in a range(n) loop.
// Track its lane value, never its address. Only the terminal loop may write
// observable storage. The emitter guards against overlapping mutable inputs.
inline Plan Extract::pipeline(const F& f){
    need(f.type=="int"&&f.params[0].type=="u8[=262144]"&&
         f.params[1].type=="u8[=262144]"&&f.params[2].type=="int[1..262144]",
         "expected two byte spans and a length");
    p.x=f.params[0].name;p.y=f.params[1].name;
    const string& n=f.params[2].name;
    set<string> names{p.x,p.y,n},local;
    size_t k=0,end=f.body.size();
    while(k<end&&f.body[k].k=="var"&&f.body[k].type=="u8[=262144]"){
        const auto& v=f.body[k++];
        need(is(v.x,"0")&&names.insert(v.name).second,"expected private zeroed span");
        local.insert(v.name);
    }
    need(!local.empty()&&local.size()<=32&&k+3<=end,"expected producers and consumer");
    auto loop=[&](const S& s){
        need(s.k=="for"&&ident(s.name)&&!names.count(s.name)&&
             call(s.x,"range",1)&&is(s.x.a[1],n),"unequal loop domains");
        p.i=s.name;plan.loops++;
    };
    auto dest=[&](const S& t){
        need(t.k=="="&&op(t.x,"[]")&&t.x.a[0].a.empty()&&is(t.x.a[1],p.i),
             "expected per-lane assignment");
        return t.x.a[0].op;
    };
    while(k+2<end&&f.body[k].k=="for"){
        const S& s=f.body[k++];loop(s);
        Env env;
        for(const S& t:s.body){
            if(t.k=="let"){
                need(t.type.empty()&&!names.count(t.name)&&t.name!=p.i&&!env.count(t.name),"shadowed local");
                int value=read(t.x,env);env.emplace(t.name,value);
            }else{
                string name=dest(t);
                need(local.count(name)&&!lanes.count(name),"multiple writes or escaping temporary");
                int value=read(t.y,env);
                lanes.emplace(name,value);bytes.push_back(value);
            }
        }
    }
    need(lanes.size()==local.size(),"unwritten temporary");
    plan.spans=local.size();
    int outputs[2];
    const auto& ret=f.body.back();
    need(ret.k=="return","expected return");
    if(k+3==end){
        auto& init=f.body[k++];
        need(init.k=="var"&&init.type.empty()&&is(init.x,"0")&&names.insert(init.name).second&&
             is(ret.x,init.name),"expected local sum");
        const auto& s=f.body[k++];loop(s);
        need(s.body.size()==1,"expected one reduction");
        auto& t=s.body.front();
        need(t.k=="+="&&is(t.x,init.name)&&op(t.y,"-"),"expected difference reduction");
        for(int j=0;j<2;j++)outputs[j]=read(t.y.a[j],{});
        plan.mode=Plan::Fold;
    }else{
        need(k+2==end&&is(ret.x,"0"),"expected final stores");
        const auto& s=f.body[k++];loop(s);
        need(s.body.size()==2&&dest(s.body[0])==p.x&&dest(s.body[1])==p.y,
             "expected two ordered stores");
        outputs[0]=read(s.body[0].y,{});
        // Observe the newly stored value if the second RHS reads x[i].
        // Both original inputs are still in registers until both stores.
        forwarded=outputs[0];
        outputs[1]=read(s.body[1].y,{});
        plan.mode=Plan::InPlace;
    }
    need(k+1==end&&plan.loops>=2,"unexpected trailing operations");
    return finish(outputs);
}
