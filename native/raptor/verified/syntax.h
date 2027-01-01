#pragma once
#include <algorithm>
#include <cctype>
#include <climits>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct E {
    string op;
    vector<E> a;
    bool operator==(const E& b) const { return op==b.op && a==b.a; }
    bool operator!=(const E& b) const { return !(*this==b); }
};
struct S {
    string k,name,type;
    E x,y;
    vector<S> body;
};
struct Param { string name,type; };
struct F { string name; vector<Param> params; vector<S> body; string type; };
string expr(const E&);
string block(const vector<S>&);
inline void need(bool ok, const string& why) {if (!ok) throw runtime_error(why);}
inline bool ident(const string& s) {
    return !s.empty() && (isalpha((unsigned char)s.front())||s.front()=='_')
      && s.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_")==string::npos;
}
struct Line {
    int number,indent;
    vector<string> t;
    int i=0;
    string peek(int n=0) const { return i+n<int(t.size())?t[i+n]:""; }
    void check(bool v,const string& m)const {need(v,"line "+to_string(number)+": "+m+" before '"+peek()+"'");}
    void end() const {check(peek().empty(),"extra tokens");}
    string next(){check(!peek().empty(),"expected token"); return t[i++];}
    string id(){check(ident(peek()),"expected identifier");return next();}
    bool take(const string& s){if(peek()!=s)return false;++i;return true;}
    void eat(const string& s){check(take(s),"expected "+s);}
    string type(){
        string s;
        if (take("unlim"))s="unlim";
        s+=id();
        if(peek()=="["||peek()=="{"){
            do{
                string close=next()=="["?"]":"}";
                s+=close=="]"?"[":"{";
                while(!take(close)){
                    string n=next();
                    check(n=="-"||n=="="||n==".."||n.find_first_not_of("0123456789")==string::npos,"bad type");
                    s+=n;
                }
                s+=close;
            }while(peek()=="[");
        }
        return s;
    }
    static int precedence(const string& op){
        if(op=="or")return 2;
        if(op=="and")return 3;
        if(op=="<"||op=="<="||op==">"||op==">="||op=="=="||op=="!=")return 4;
        if(op=="|")return 5;
        if(op=="^")return 6;
        if(op=="&")return 7;
        if(op=="<<"||op==">>")return 8;
        if(op=="+"||op=="-")return 9;
        if(op=="*"||op=="/"||op=="%")return 10;
        return 0;
    }
    static bool containsCall(const E& e){
        if(e.op=="call")return true;
        for(const auto& child:e.a)if(containsCall(child))return true;
        return false;
    }
    E parse(int minp=1){
        E l;
        if(take("(")){l=parse();eat(")");}
        else if(peek()=="-"||peek()=="+"||peek()=="not"){
            string o=next();l=E{o,{parse(o=="not"?4:11)}};
        }else if(peek()=="|"||peek()=="lambda"){
            bool lam=next()=="lambda";auto arg=id();eat(lam?":":"|");
            l=E{"lambda",{{arg,{}},parse()}};
        }else{
            auto v=next();check(ident(v)||isdigit((unsigned char)v[0])||v[0]=='"',"expected value");
            l=E{v,{}};
        }
        for(;;){
            if(take("(")){
                E c{"call",{l}};
                if(!take(")")){do{c.a.push_back(parse());}while(take(","));eat(")");}
                l=move(c);
            }else if(take("[")){
                auto sub=parse();eat("]");l=E{"[]",{l,sub}};
            }else if(take(".")) l=E{".",{l,{id(),{}}}};
            else if(minp==1 && take("if")){
                E cond=parse(2);eat("else");l=E{"?:",{cond,l,parse()}};
            }else{
                int p=precedence(peek());if(p<minp)break;
                auto o=next();auto r=parse(p+1);
                l=E{o,{l,r}};
                if(p==4)while(precedence(peek())==4){
                    check(!containsCall(r),"bind the middle call before comparing");
                    string op=next();auto last=parse(5);l=E{"and",{l,E{op,{r,last}}}};r=move(last);
                }
            }
        }
        return l;
    }
};
inline Line lex(const string& s,int n){
    size_t pos=0;
    while(pos<s.size() && s[pos]==' ')++pos;
    Line l{n,int(pos),{}};
    while(pos<s.size()){
        size_t start=pos;
        unsigned char b=s[pos++];
        if(b=='#')break;
        if(b==' '||b=='\r')continue;
        if(isalpha(b)||b=='_'){
            while(pos<s.size() && (isalnum((unsigned char)s[pos])||s[pos]=='_'))pos++;
        }else if(isdigit(b)){
            while(pos<s.size() && isdigit((unsigned char)s[pos]))pos++;
            l.check(pos==s.size() || !(isalpha((unsigned char)s[pos])||s[pos]=='_'),"missing numeric separator");
        }else if(b=='"'){
            while(pos<s.size()&&s[pos]!='"'){
                if(s[pos]=='\\')pos++;
                pos++;
            }
            l.check(pos<s.size(),"unterminated string");pos++;
        }else if(pos<s.size()&&((s[pos]=='='&&strchr("+*/-=<>!",b))||
                    (s[pos]==b&&strchr(".<>",b))||(b=='-'&&s[pos]=='>')))pos++;
        else l.check(strchr("()[]=<>+-*/%,:|^&.{}",b)!=nullptr,"invalid character");
        l.t.push_back(s.substr(start,pos-start));
    }
    return l;
}
inline E parse_expr(const string& s){
    auto l=lex(s,0);auto e=l.parse();l.end();return e;
}
struct Module{
    vector<Line> lines;
    size_t i=0;
    map<string,E> constants;
    vector<F> functions;
    vector<S> suite(int parent){
        need(i<lines.size() && lines[i].indent>parent,"expected indented suite");
        int ind=lines[i].indent;need(ind==parent+4,"use four spaces per indentation level");
        vector<S> body;
        while(i<lines.size()&&lines[i].indent>=ind){
            Line& l=lines[i++];l.check(l.indent==ind,"inconsistent indentation");
            S s;string k=l.peek();bool nested=false;
            if(k=="if"||k=="elif"||k=="while"||k=="match"||k=="else"||k=="ok"||k=="err"){
                s.k=l.next();nested=true;
                if(k=="ok"||k=="err"){l.eat("(");s.name=l.id();l.eat(")");}
                else if(k!="else")s.x=l.parse();
            }else if(l.take("for")){
                s.k=k;s.name=l.id();if(l.take(","))s.name+=","+l.id();
                l.eat("in");s.x=l.parse();nested=true;
            }else if(k=="let"||k=="var"){
                s.k=l.next();s.name=l.id();if(l.take(":"))s.type=l.type();
                l.eat("=");s.x=l.parse();
            }else if(k=="return"||k=="require"||k=="break"||k=="continue"){
                s.k=l.next();if(!l.peek().empty())s.x=l.parse();
            }else{
                s.x=l.parse();s.k=l.peek().empty()?"expr":l.next();
                if(s.k!="expr"){
                    l.check(s.k=="="||s.k=="+="||s.k=="-="||s.k=="*=","invalid assignment");
                    s.y=l.parse();
                }
            }
            if(nested){l.eat(":");s.body=suite(ind);}
            l.end();body.push_back(move(s));
        }
        return body;
    }
    explicit Module(const string& in){
        int n=0;
        for(size_t off=0;off<in.size();){
            auto end=in.find('\n',off);
            auto l=lex(in.substr(off,end-off),++n);
            if(!l.t.empty())lines.push_back(move(l));
            if(end==string::npos)break;
            off=end+1;
        }
        set<string> names;
        while(i<lines.size()){
            auto &l=lines[i++]; l.check(l.indent==0,"unexpected indent");
            if(l.take("const")){
                string name=l.id();l.eat("=");l.check(names.insert(name).second,"duplicate name");
                constants[name]=l.parse();l.end();continue;
            }
            // The checked frontend has already established an explicit halt claim.
            // Unconditional nontermination and conditional claims remain Compact-only.
            l.take("pure");l.take("halt");l.eat("def");F f;f.name=l.id();
            l.check(names.insert(f.name).second,"duplicate function");
            l.eat("(");
            set<string> seen;
            if(!l.take(")")){
                do{Param p{l.id(),"int"};if(l.take(":"))p.type=l.type();
                    l.check(seen.insert(p.name).second,"duplicate parameter");f.params.push_back(move(p));
                }while(l.take(","));
                l.eat(")");
            }
            if(l.take("->"))f.type=l.type();
            l.eat(":");l.end();f.body=suite(0);functions.push_back(move(f));
        }
        need(!functions.empty(),"no functions");
    }
};
