// Raptor native word profile. Parse source, lower loops, emit and link locally.
#include "syntax.h"
#include <cerrno>
#include <memory>
#include <sys/wait.h>
#include <unistd.h>
#include <fcntl.h>
#include <spawn.h>

static bool callof(const E& x,const string& n,int arity){
    return x.op=="call" && (int)x.a.size()==arity+1 && x.a[0]==E{n,{}};
}
static bool numeral(const string& s){
    return !s.empty() && s.find_first_not_of("0123456789")==string::npos;
}
static bool number(const E& e,long& v){
    if(e.op=="-" && e.a.size()==1 && number(e.a[0],v) && v!=LONG_MIN){v=-v;return true;}
    if(!numeral(e.op)||!e.a.empty())return false;
    v=stol(e.op);return true;
}
struct Type{
    string base="int";
    long lo=LONG_MIN,hi=LONG_MAX;
    vector<long> dims;
    bool known=false;
};
static long integer(const string& s){
    size_t n=0;long r=stol(s,&n);need(n==s.size(),"invalid number");return r;
}
static Type typeOf(const string& t){
    Type r;
    size_t n=t.find_first_of("[{");
    if(t!="")r.base=t.substr(0,n);
    need(r.base=="text"||r.base=="int"||r.base=="unlimint"||r.base=="u8"||r.base=="bool"||r.base=="fn","unknown type "+t);
    if(r.base=="u8"){r.lo=0;r.hi=255;}
    if(r.base=="bool"){r.lo=0;r.hi=1;}
    if(n==string::npos)return r;
    long cells=1;
    for(;n<t.size();){
        auto m=t.find(t[n]=='['?']':'}',n);need(m!=string::npos,"invalid type");
        string v=t.substr(n+1,m-1-n);auto p=v.find("..");
        if(p!=string::npos){
            r.lo=integer(v.substr(0,p));r.hi=integer(v.substr(p+2));
            need(r.lo<=r.hi&&r.dims.empty(),"invalid bounds");
        }else if(r.base=="text"){r.lo=0;r.hi=integer(v);need(r.hi>=0,"text length");}
        else{
            need(!v.empty()&&v.front()=='=',"fixed array required");
            long size=integer(v.substr(1));need(size>0 && size<=262144/cells,"array size");cells*=size;
            r.dims.push_back(size);
        }
        n=m+1;
    }
    return r;
}
static Module *mod;
// The checked frontend uses guarded loops and checked arithmetic. The
// ordinary optimizing profile still requires word-range input guarantees.
static bool guardWords=false;
static bool calls(const E& e){return Line::containsCall(e);}
static bool realExpr(const E& e){
    if(callof(e,"real",1)||callof(e,"sqrt",1))return true;
    if(e.op=="?:" && e.a.size()==3)return realExpr(e.a[1])||realExpr(e.a[2]);
    if(e.op=="+"||e.op=="-"||e.op=="*"||e.op=="/")
        for(const auto& c:e.a)if(realExpr(c))return true;
    return false;
}
static map<string,Type> vars;
static set<string> writable;
static int counter;
static string uniqueName(){return "r"+to_string(++counter);}
static string variable(const string& name){need(ident(name),"expected variable");return "v_"+name;}
static const F *lookup(const string& name){
    for(auto& f:mod->functions)if(f.name==name)return &f;
    return nullptr;
}
static string lit(long n) {
    return n==LONG_MIN?"(-9223372036854775807L-1L)":to_string(n)+"L";
}
static string rangecheck(string v,Type ty){
    string s;
    if(ty.lo!=LONG_MIN)s+=v+" < "+lit(ty.lo);
    if(ty.hi!=LONG_MAX)s+=(s.empty()?"":" || ")+v+" > "+lit(ty.hi);
    return s;
}
static void bindVar(const string& name,const Type& ty,bool write=false){
    need(ident(name)&&!vars.count(name)&&!mod->constants.count(name),"invalid or duplicate local "+name);
    vars[name]=ty;if(write)writable.insert(name);
}
static string defineVar(string n,Type ty,bool param=false){
    string s=ty.base=="text"?"const unsigned char *":ty.base=="u8"?"unsigned char ":"long ";
    s+=variable(n);
    for(long d:ty.dims)s+="["+to_string(d)+"]";
    if(param)need(ty.base!="fn","unsupported higher-order parameter");
    return s;
}
static string lenText(string name){
    need(vars.count(name)&&vars.at(name).base=="text","text length required");
    return "len_"+name;
}
// A fact is created only for a single guarded statement, never at a join.
static const E *dominatingGuard=nullptr;
static bool proofLowering=false;
static bool guardProves(const E& i,long n){
    if(!proofLowering || !dominatingGuard || !i.a.empty() || !vars.count(i.op))return false;
    auto& ty=vars.at(i.op);
    if(ty.base!="int"||!ty.dims.empty())return false;
    auto& test=*dominatingGuard;
    return test==parse_expr(i.op+"<0 or "+i.op+">="+to_string(n)) ||
           test==parse_expr(i.op+">="+to_string(n)+" or "+i.op+"<0");
}
static string idx(const E& x){
    vector<E> indices;auto *t=&x;
    while(t->op=="[]"){indices.push_back(t->a[1]);t=&t->a[0];}
    auto name=t->op; need(vars.count(name),"unknown array "+name);
    const auto& ty=vars.at(name);
    bool bytes=ty.base=="text";
    need((bytes?1:ty.dims.size())==indices.size(),"array rank mismatch");
    string r=variable(name),pre;
    bool order=indices.size()>1 && any_of(indices.begin(),indices.end(),calls);
    for(size_t j=0;j<indices.size();++j){
        const E& i=indices[indices.size()-1-j];auto val=expr(i);long n=bytes?0:ty.dims[j];
        long q;
        // Compact normalizes a negative constant on the FIRST subscript.
        // Dynamic negative indexes and second subscripts never wrap.
        if(j==0){
            const E& c=(i.a.empty()&&mod->constants.count(i.op))?mod->constants.at(i.op):i;
            if(number(c,q)&&q<0)val="("+string(bytes?lenText(name):lit(n))+"+"+lit(q)+")";
        }
        bool proven=!bytes && ((number(i,q)&&q>=0&&q<n)||
            (i.op=="&"&&number(i.a[1],q)&&q>=0&&q<n)||
            (vars.count(i.op)&&vars[i.op].known&&!writable.count(i.op)&&vars[i.op].lo>=0&&vars[i.op].hi<n));
        if(!proven && !bytes)proven=guardProves(i,n);
        if(!proven)val="check_index("+val+","+(bytes?lenText(name):lit(n))+")";
        if(order){string temp=uniqueName();pre+="long "+temp+"="+val+";";val=temp;}
        r+="["+val+"]";
    }
    return order?"(*({"+pre+"&"+r+";}))":r;
}
// A nonnegative product or sum can use a 32-bit modulus when its entire
// range fits. Only trust checked arguments and immutable induction variables.
static bool u32Bound(const E& e,long& limit){
    if(number(e,limit))return limit>=0 && limit<=UINT_MAX;
    if(e.a.empty() && vars.count(e.op) && !writable.count(e.op)){
        const auto& v=vars.at(e.op);
        limit=v.hi;
        return v.known && v.dims.empty() && v.base!="text" && v.lo>=0 && limit<=UINT_MAX;
    }
    long a,b;
    if((e.op!="+" && e.op!="*") || e.a.size()!=2 || !u32Bound(e.a[0],a) || !u32Bound(e.a[1],b))return false;
    unsigned long value=e.op=="+"?a+b:(unsigned long)a*b;
    if(value>UINT_MAX)return false;
    limit=value;
    return true;
}
string expr(const E& e){
    auto& a=e.a;auto& o=e.op;
    if(a.empty()){
        if(numeral(o))return lit(stol(o));
        if(o=="true"||o=="false")return o=="true"?"1L":"0L";
        if(mod->constants.count(o))return "c_"+o;
        need(vars.count(o),"unbound symbol "+o);return variable(o);
    }
    if(o=="[]")return idx(e);
    if(o=="call"){
        string id=a[0].op;
        if(callof(e,"len",1))return lenText(a[1].op);
        if(callof(e,"real",1))return "((double)("+expr(a[1])+"))";
        if(callof(e,"sqrt",1))return "__builtin_sqrt("+expr(a[1])+")";
        bool minmax=(id=="max"||id=="min")&&a.size()>=3;
        auto f=lookup(id);
        if(!minmax)need(f && a[0].a.empty() && a.size()==f->params.size()+1,"unknown callee/arity: "+id);
        // A function can mutate an array that another argument reads.
        // Capture each value, including plain reads, in source order.
        bool order=a.size()>=3 && any_of(a.begin()+1,a.end(),calls);
        string prefix,body=minmax?"":"fn_"+id+"(";
        for(size_t j=1;j<a.size();++j){
            if(!minmax){
                auto ty=typeOf(f->params[j-1].type);
                if(!ty.dims.empty())
                    need(vars.count(a[j].op)&&vars.at(a[j].op).dims==ty.dims&&vars.at(a[j].op).base==ty.base,"array argument mismatch");
            }
            string value=expr(a[j]);
            if(order){
                string saved=uniqueName();prefix+="__auto_type "+saved+"=("+value+");";value=saved;
            }
            if(minmax)body=j==1?value:"r_"+id+"("+body+","+value+")";
            else body+=(j>1?",":"")+value;
        }
        if(!minmax)body+=")";
        return order?"({"+prefix+body+";})":body;
    }
    if(o=="?:")return "("+expr(a[0])+"?"+expr(a[1])+":"+expr(a[2])+")";
    if(a.size()==1 && guardWords && o=="-" && !realExpr(e))
        return "r_sub(0L,"+expr(a[0])+")";
    if(a.size()==1)return "("+string(o=="not"?"!":o)+expr(a[0])+")";
    need(Line::precedence(o)>0 && a.size()==2,"unsupported operation "+o);
    string op=o=="and"?"&&":o=="or"?"||":o;
    string left=expr(a[0]),right=expr(a[1]);
    string prefix;
    if(op!="&&" && op!="||" && (calls(a[0])||calls(a[1]))){
        string first=uniqueName(),second=uniqueName();
        prefix="__auto_type "+first+"=("+left+");__auto_type "+second+"=("+right+");";
        left=first;right=second;
    }
    auto finish=[&](string val){return prefix.empty()?val:"({"+prefix+val+";})";};
    if((o=="/" || o=="%") && !realExpr(a[0])&&!realExpr(a[1])){
        long v,hi;
        if(o=="%" && number(a[1],v) && v>0 && v<=UINT_MAX && u32Bound(a[0],hi))
            return finish("((long)((unsigned)("+left+") % "+to_string(v)+"U))");
        if(!number(a[1],v)||v<=0) return finish((o=="/"?"r_div(":"r_rem(")+left+","+right+")");
    }
    if(op=="<<"||op==">>")throw runtime_error("shift unsupported");
    if(guardWords && !realExpr(e) && (op=="+"||op=="-"||op=="*"))
        return finish(string(op=="+"?"r_add(":op=="-"?"r_sub(":"r_mul(")+left+","+right+")");
    return finish("("+left+" "+op+" "+right+")");
}
static string scoped(const vector<S>& b){
    auto old=vars;auto w=writable;
    string r=block(b);vars=move(old);writable=move(w);return "{\n"+r+"}\n";
}
#include "textopt.h"
#include "stream.h"
#include "optimal.h"
static bool optloop(const S&,string&);
static string loop(const S& s){
    string code;
    if(proofLowering && stream::extract(s,code))return code;
    if(optloop(s,code))return code;
    auto old=vars;auto w=writable;
    const auto& x=s.x;auto id=s.name;
    string start="0L",end,init;Type ty;
    if(callof(x,"range",1)||callof(x,"range",2)){
        if(x.a.size()==3)start=expr(x.a[1]);
        end=expr(x.a.back());
        if(x.a.size()==2)ty.lo=0;
        else {long first;if(number(x.a[1],first))ty.lo=first;}
        long v;auto& b=x.a.back();
        if(number(b,v)&&v>0)ty.hi=v-1;
        if(vars.count(b.op)&&!writable.count(b.op)&&vars[b.op].hi>0)ty.hi=vars[b.op].hi-1;
    }else{
        bool en=callof(x,"enumerate",1);
        auto text=en?x.a[1].op:x.op;
        auto sep=id.find(',');
        string ch=id;
        if(en){need(sep!=string::npos,"expected an index and a byte");ch=id.substr(sep+1);id=id.substr(0,sep);}
        else id=uniqueName()+"_iterator";
        end=lenText(text);
        ty.lo=0;ty.hi=vars.at(text).hi-1;
        bindVar(ch,typeOf("u8"));
        init="long "+variable(ch)+"="+variable(text)+"["+variable(id)+"];\n";
    }
    auto v=variable(id);auto last=uniqueName();
    ty.known=true;bindVar(id,ty);
    string saved;
    if(x.a.size()==3 && calls(x)){
        string first=uniqueName();saved="long "+first+"="+start+";";start=first;
    }
    string result="{"+saved+"long "+last+"="+end+"; for(long "+v+"="+start+";"+v+"<"+last+"; ++"+v+"){\n"+init+block(s.body)+"}}\n";
    vars=move(old);writable=move(w);return result;
}
string block(const vector<S>& b){
    string r;
    auto outerGuard=dominatingGuard;
    const S *prev=nullptr;
    for(const S& s:b){
        auto k=s.k;
        dominatingGuard=nullptr;
        if(prev && prev->k=="if" && prev->body.size()==1 && prev->body[0].k=="return"
           && (k=="="||k=="return"||k=="let"||k=="var")
           && !calls(s.x) && !calls(s.y)) dominatingGuard=&prev->x;
        prev=&s;
        if(k=="var"||k=="let"||(k=="="&&s.x.a.empty()&&!vars.count(s.x.op))){
            Type ty=typeOf(s.type);
            string id=k=="="?s.x.op:s.name;
            auto value=expr(k=="="?s.y:s.x);bindVar(id,ty,k!="let");
            auto decl=defineVar(id,ty);
            if(ty.dims.empty())r+=decl+"="+value+";\n";
            else{
                string v=variable(id);
                r+=decl+" __attribute__((aligned(64)));\n";
                string name=uniqueName(),tmp=uniqueName();
                need(ty.dims.size()==1||ty.dims.size()==2,"at most 2 dimensions");
                if(value=="0L"){
                    r+="__builtin_memset("+v+",0,sizeof "+v+");\n";
                    continue;
                }
                string write=ty.dims.size()==1?v+"["+name+"]":v+"["+name+"/"+lit(ty.dims[1])+"]["+name+"%"+lit(ty.dims[1])+"]";
                r+="{long "+tmp+"="+value+";for(long "+name+"=0;"+name+"<"+lit(ty.dims.size()==1?ty.dims[0]:ty.dims[0]*ty.dims[1])+";"+name+"++)"+write+"="+tmp+";}\n";
            }
        }else if(k=="if"||k=="elif"||k=="while"){
            string test=expr(s.x);
            r+=(k=="elif"?"else if":k)+"("+test+")"+scoped(s.body);
        }else if(k=="else")r+="else "+scoped(s.body);
        else if(k=="for")r+=loop(s);
        else if(k=="return")r+="return "+expr(s.x)+";\n";
        else if(k=="break"||k=="continue")r+=k+";\n";
        else if(k=="expr")r+=expr(s.x)+";\n";
        else if(k=="require")r+="if(!("+expr(s.x)+"))r_stop();\n";
        else if(k=="match"){
            need(callof(s.x,"finite_int",1)&&s.body.size()==2&&s.body[0].k=="ok"&&s.body[1].k=="err","unsupported match");
            auto& yes=s.body[0];
            string v=uniqueName();
            r+="{double "+v+"="+expr(s.x.a[1])+"; if("+v+">=-0x1p63 && "+v+"<0x1p63 && (double)(long)"+v+"=="+v+"){\n";
            bindVar(yes.name,Type{});
            r+="long "+variable(yes.name)+"=(long)"+v+";"+scoped(yes.body);
            vars.erase(yes.name);
            r+="}else "+scoped(s.body[1].body)+"}\n";
        }else{
            auto t=&s.x;while(t->op=="[]")t=&t->a[0];
            need(writable.count(t->op),"immutable destination "+t->op);
            need(s.x.op=="[]"||vars.at(t->op).dims.empty(),"array assignment");
            string dst=expr(s.x),value=expr(s.y);
            if(calls(s.x)||calls(s.y)||(guardWords&&k!="=")){
                string addr=uniqueName();
                r+="{__auto_type "+addr+"=&("+dst+");";
                dst="(*"+addr+")";
                if(k!="="){
                    string old=uniqueName();
                    r+="long "+old+"="+dst+";";
                    value=guardWords?string(k=="+="?"r_add(":k=="-="?"r_sub(":"r_mul(")+old+","+value+")"
                                      :"("+old+k.substr(0,1)+"("+value+"))";
                }
                r+=dst+"="+value+";}\n";
            }else r+=dst+k+value+";\n";
        }
    }
    dominatingGuard=outerGuard;
    return r;
}
#if __has_include("textopt.h")
#include "textopt.h"
#else
static bool textopt(const vector<F>&,const F&,string&){return false;}
#endif
#include "reduce.h"
#include "direct.h"
#if __has_include("reverse.h")
#include "reverse.h"
#else
static bool reverseOpt(const F&,string&){return false;}
#endif

#include "wide.h"
static string preamble(){
    string result=R"C(
#include "rt.h"
static __attribute__((noreturn,cold)) void r_stop(void){
    rt_error(3);
    __asm__ volatile("syscall"::"a"(60L),"D"(1L):"rcx","r11","memory");
    __builtin_unreachable();
}
static __attribute__((noreturn,cold)) void r_limit(void){
    rt_error(5);
    __asm__ volatile("syscall"::"a"(60L),"D"(1L):"rcx","r11","memory");
    __builtin_unreachable();
}
static inline long r_add(long x,long y){long r;if(__builtin_add_overflow(x,y,&r))r_limit();return r;}
static inline long r_sub(long x,long y){long r;if(__builtin_sub_overflow(x,y,&r))r_limit();return r;}
static inline long r_mul(long x,long y){long r;if(__builtin_mul_overflow(x,y,&r))r_limit();return r;}
static inline long r_div(long a,long b){if(!b)r_stop();if(b==-1 && a==(-9223372036854775807L-1L))r_limit();return a/b;}
static inline long r_rem(long a,long b){if(!b)r_stop();return b==-1?0:a%b;}
static inline long check_index(long i,long n){if((unsigned long)i>=(unsigned long)n)r_stop();return i;}
static inline long r_min(long a,long b){return a<b?a:b;}
static inline long r_max(long a,long b){return a>b?a:b;}
)C";
    return result;
}
static string source(Module& m){
    mod=&m;auto& last=m.functions.back();
    string result=preamble();
    for(auto& [k,v]:m.constants){
        long d;need(number(v,d),"only integer constants supported");result+="#define c_"+k+" "+lit(d)+"\n";
    }
    string main="int raptor_main(long argc,char**argv){\nif(argc!="+to_string(last.params.size()+1)+")return rt_error(1);\n";
    string special;
    if(product(last))return result+main+"return rt_fact(argv[1]);}\n";
    if(pipeline(last,special))return result+main+special+"}\n";
    if(guardWords&&wide::lower(m,main,result))return result;
    if(last.params.empty()&&last.body.size()==1&&last.body[0].k=="expr"&&callof(last.body[0].x,"print",1)){
        auto s=last.body[0].x.a[1].op;
        need(s.size()>=2&&s[0]=='"'&&s.back()=='"'&&s.find('\\')==string::npos,"plain text literal required");
        return result+main+"return rt_line("+s+","+to_string(s.size()-2)+");}\n";
    }
    for(auto& f:m.functions){
        vars.clear();writable.clear();
        string sig="static inline long fn_"+f.name+"(",pre,body;
        for(auto& p:f.params){
            auto ty=typeOf(p.type);ty.known=true;bindVar(p.name,ty,!ty.dims.empty());
            if(sig.back()!='(')sig+=",";
            sig+=defineVar(p.name,ty,true);
            if(ty.base=="text"){
                pre+="long "+lenText(p.name)+"=rt_len((const char*)"+variable(p.name)+");\n";
                if(ty.hi!=LONG_MAX)pre+="if("+lenText(p.name)+">"+lit(ty.hi)+")r_stop();\n";
            }else if(ty.dims.empty()){
                string check=rangecheck(variable(p.name),ty);if(!check.empty())pre+="if("+check+")r_stop();\n";
            }
        }
        auto initial=vars;auto w=writable;
        if(proofLowering && textpass::builtin(m.functions,"range") &&
           (optimal::select(f,body) || stream::reverse_bytes(f,body) || stream::packed_sum(f,body) || stream::count(f,body))){
            // Matched pure byte maps and reductions retain parameter checks.
        }else if(!triangle(f,body)&&(!reverseOpt(f,body)&&!minScan(f,body)&&!treeFold(f,body)&&!textopt(m.functions,f,body))){
            vars=initial;writable=w;body=block(f.body);
        }
        result+=sig+"){\n"+pre+body+"\nreturn 0L;}\n";
    }
    string call="fn_"+last.name+"(";
    for(size_t j=0;j<last.params.size();++j){
        string index=to_string(j+1),v="arg"+index,a="argv["+index+"]";
        auto ty=typeOf(last.params[j].type);
        need(ty.dims.empty(),"entry array type requires a dedicated reduction");
        if(ty.base=="text"){
            main+="const unsigned char* "+v+"=(const unsigned char*)"+a+";\n";
            if(ty.hi!=LONG_MAX)main+="if(rt_len("+a+")>"+lit(ty.hi)+")return rt_error(4);\n";
        }else{
            main+="long "+v+";{int e=rt_parse("+a+",&"+v+");if(e)return rt_error(e);}\n";
            string check=rangecheck(v,ty);if(!check.empty())main+="if("+check+")return rt_error(3);\n";
        }
        if(j)call+=",";
        call+=v;
    }
    return result+main+"return rt_print("+call+"));}\n";
}
static void run(vector<string> args){
    vector<char*> argv;for(auto& s:args)argv.push_back(s.data());argv.push_back(nullptr);
    pid_t pid;int err=posix_spawnp(&pid,argv[0],nullptr,nullptr,argv.data(),environ);
    need(!err,args[0]+": "+strerror(err));int status=0;
    while(waitpid(pid,&status,0)<0)need(errno==EINTR,"waitpid failed");
    need(WIFEXITED(status)&&!WEXITSTATUS(status),args[0]+" failed");
}
static string parent(const string& name){
    auto pos=name.rfind('/');
    if(pos==string::npos)return ".";
    return pos?name.substr(0,pos):"/";
}
static string resolved(const string& path){
    unique_ptr<char,decltype(&free)> p(realpath(path.c_str(),nullptr),free);
    need(bool(p),"cannot resolve "+path);return p.get();
}
static string readFile(const string& path){
    unique_ptr<FILE,int (*)(FILE *)> file(fopen(path.c_str(),"rb"),fclose);
    need(bool(file),"cannot open "+path);
    char data[8192];string out;
    while(size_t n=fread(data,1,sizeof data,file.get()))out.append(data,n);
    need(!ferror(file.get()),"cannot read "+path);return out;
}
static void writeFile(const string& path,const string& text){
    FILE* f=fopen(path.c_str(),"wb");need(f,"cannot create "+path);
    size_t n=fwrite(text.data(),1,text.size(),f);
    int status=fclose(f);need(status==0&&n==text.size(),"cannot write "+path);
}
struct Work{
    string dir;
    explicit Work(const string& base):dir(resolved(base)+"/.raptor-XXXXXX"){
        need(mkdtemp(dir.data()),"cannot create staging directory");
    }
    ~Work(){
        int fd=open(dir.c_str(),O_DIRECTORY|O_RDONLY|O_CLOEXEC);
        if(fd>=0){
            for(auto name:{"unit.c","unit.s","unit.o","program","entry.o"})unlinkat(fd,name,0);
            close(fd);
        }
        rmdir(dir.c_str());
    }
};
int main(int argc,char** argv){
    try{
        string path,dest,object;bool dump=false,lowered=false;
        for(int i=1;i<argc;++i){
            string a=argv[i];
            if(a=="-o"&&i+1<argc)dest=argv[++i];
            else if(a=="--object"&&i+1<argc)object=argv[++i];
            else if(a=="--emit-c")dump=true;
            else if(a=="--layout-body")lowered=true;
            else if(a=="--guard-words")guardWords=true;
            else if(a=="--verified-lowering")proofLowering=true;
            else if(path.empty()&&a.size()&&a[0]!='-')path=a;
            else throw runtime_error("usage: raptorc input.rap -o program [--object file.o] [--emit-c]");
        }
        need(!path.empty()&&(dump||!dest.empty()),"expected a source and -o output");
        need(!proofLowering||guardWords,"checked arithmetic required");
        unique_ptr<Module> m;
        string c;
        if(lowered){
            need(proofLowering && path.rfind("/proc/self/fd/",0)==0,"expected staged layout");
            c=preamble()+readFile(path);
        }else{
            m=make_unique<Module>(readFile(path)); c=source(*m);
        }
        if(dump){need(fwrite(c.data(),1,c.size(),stdout)==c.size()&&!fflush(stdout),"cannot write source");return 0;}
        string root=parent(resolved("/proc/self/exe"));
        Work work(parent(dest));
        auto src=work.dir+"/unit.c",obj=work.dir+"/unit.o",program=work.dir+"/program",entry=work.dir+"/entry.o";
        auto assembly=work.dir+"/unit.s";
        string stub;
        if(m && directStub(m->functions.back(),stub)){
            writeFile(assembly,stub);
        }else{
            writeFile(src,c);
            run({RAPTOR_CC1,"-quiet","-nostdinc",lowered?"-O3":"-O2",RAPTOR_ARCH,RAPTOR_TUNE,
                 "-ffp-contract=off","-fno-math-errno","-fPIE","-ffreestanding","-fno-builtin",
                 "-fno-stack-protector","-fno-asynchronous-unwind-tables","-fwrapv",
                 "-fno-tree-loop-distribute-patterns","-Werror=implicit-function-declaration","-I",root,src,"-o",assembly});
        }
        run({"as","--64",assembly,"-o",obj});
        vector<string> ld={"ld","--gc-sections","-pie","--no-dynamic-linker","--defsym=raptor_pie=1","-T",root+"/flat.ld",root+"/boot.o",obj,root+"/rt.o","-o",program};
        run(ld);
        if(!object.empty()){
            run({"ld","-r","--gc-sections","-u","_start",root+"/boot.o",obj,root+"/rt.o","-o",entry});
            writeFile(object,readFile(entry));
        }
        need(!rename(program.c_str(),dest.c_str()),"cannot install program");
        return 0;
    }catch(const exception& e){fprintf(stderr,"raptorc: %s\n",e.what());return 1;}
}
