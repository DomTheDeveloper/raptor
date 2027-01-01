#pragma once
// Scalar-only lowering with checked signed-128 arithmetic and runtime promotion.
// No changes to the array, call or loop ABIs.
namespace wide {
static constexpr const char *support="#include \"scalar.h\"\n";
struct Emit {
    set<string> names;
    unsigned temp=0;
    // Return an empty string for unsupported forms so the ordinary compiler
    // sees the entire module. There is no implicit conversion back to a word.
    string value(const E& e){
        const auto& a=e.a;
        const auto& o=e.op;
        if(a.empty()){
            if(numeral(o)){
                unsigned __int128 v=0,hi=((unsigned __int128)1<<127)-1;
                for(char c:o){
                    unsigned digit=c-'0';
                    if(v>(hi-digit)/10)return "w_digits(\""+o+"\")";
                    v=v*10+digit;
                }
                return "w_small((ws)(((wu)"+to_string((unsigned long)(v>>64))+"UL<<64)|"+
                       to_string((unsigned long)v)+"UL))";
            }
            if(o=="true"||o=="false")return o=="true"?"w_small(1)":"w_small(0)";
            return names.count(o)?variable(o):"";
        }
        string x=value(a.front());
        if(x.empty())return "";
        if(a.size()==1){
            if(o=="-")return "w_sub(w_small(0),"+x+")";
            if(o=="+")return x;
            if(o=="not")return "w_small(!w_truth("+x+"))";
            return "";
        }
        string y=value(a[1]);
        if(y.empty())return "";
        if(o=="?:"&&a.size()==3){
            string z=value(a[2]);
            return z.empty()?"":"(w_truth("+x+")?"+y+":"+z+")";
        }
        if(a.size()!=2)return "";
        if(o=="and"||o=="or")return "w_small(w_truth("+x+")"+(o=="and"?"&&":"||")+"w_truth("+y+"))";
        // Even two pure computations may fail differently. Preserve source
        // order and evaluate each expression only once.
        string left="wa"+to_string(++temp),right="wb"+to_string(temp);
        string code="({wi "+left+"="+x+";wi "+right+"="+y+";";
        if(o=="+"||o=="-"||o=="*")
            code+=string(o=="+"?"w_add(":o=="-"?"w_sub(":"w_mul(")+left+","+right+")";
        else if(o=="/"||o=="%")
            code+="w_divrem("+left+","+right+","+(o=="%"?"1":"0")+")";
        else if(Line::precedence(o)==4)code+="w_small(w_cmp("+left+","+right+")"+o+"0)";
        else return "";
        return code+";})";
    }
    bool body(const vector<S>& b,string& out){
        for(auto& s:b){
            if(s.k=="else"){
                out+="else{";
                if(!body(s.body,out))return false;
                out+="}";
                continue;
            }
            if(s.k!="return"&&s.k!="require"&&s.k!="if"&&s.k!="elif"&&s.k!="let")return false;
            string x=value(s.x);
            if(x.empty())return false;
            if(s.k=="return")out+="return w_print("+x+");";
            else if(s.k=="require")out+="if(!w_truth("+x+"))r_stop();";
            else if(s.k=="let"){
                if(!s.type.empty()&&s.type!="int"&&s.type!="unlimint")return false;
                if(!names.insert(s.name).second)return false;
                out+="const wi "+variable(s.name)+"="+x+";";
            }else{
                auto enclosing=names;
                out+=(s.k=="if"?string("if(w_truth("):string("else if(w_truth("))+x+")){";
                if(!body(s.body,out))return false;
                out+="}";
                names=move(enclosing);
            }
        }
        return true;
    }
};
static bool lower(const Module& m,const string& main,string& result){
    if(m.functions.size()!=1||!m.constants.empty())return false;
    const auto& f=m.functions[0];
    if(f.type!=""&&f.type!="int"&&f.type!="unlimint")return false;
    Emit emitter;
    string code="w_reset();";
    for(auto& p:f.params){
        auto t=typeOf(p.type);
        if((t.base!="int"&&t.base!="unlimint")||!t.dims.empty())return false;
        string v=variable(p.name);
        emitter.names.insert(p.name);
        code+="wi "+v+";{long input;int e=rt_parse(argv["+to_string(emitter.names.size())+"],&input);if(e)return rt_error(e);";
        string check=rangecheck("input",t);
        if(!check.empty())code+="if("+check+")return rt_error(3);";
        code+=v+"=w_small(input);}";
    }
    if(!emitter.body(f.body,code))return false;
    result+=support+main+code+"return rt_error(3);}\n";
    return true;
}
}
