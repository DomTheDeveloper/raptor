// Run at the suite root, after compiling the same text.c as the runtime.
// gcc -O3 -c raptor/text.c -o /tmp/rttext.o
// g++ -std=c++17 -O1 raptor/test_text.cpp /tmp/rttext.o -o /tmp/test_text
// /tmp/test_text tri/cases
#include "syntax.h"
#include <iostream>
#include <fstream>
#include <random>
#include <cassert>
#include <numeric>
static bool emitted=false;
string expr(const E& e){return "v_"+e.op;}
string block(const vector<S>&){emitted=true;return "";}
static string scoped(const vector<S>& b){return block(b);}
static string lenText(string n){return "len_"+n;}
#include "textopt.h"
extern "C" {
long rt_distance(const unsigned char*,long,const unsigned char*,long);
long rt_affine_repeat(long,long,unsigned long,unsigned long,long,long);
void rt_capture(const long*,const long*,long,long,long*);
int rt_extrapolate(const long*,long*,long,long,long*,long);
}
static string replace1(string s, string pat, string val){
    auto i=s.find(pat);assert(i!=string::npos);return s.replace(i,pat.size(),val);
}
static string rename_all(string s, string pat, string val){
    size_t start=0;
    while((start=s.find(pat,start))!=string::npos){s.replace(start,pat.size(),val);start+=val.size();}
    return s;
}
static void check(string s, string marker=""){
    Module m(s);string out;emitted=false;
    bool ok=textopt(m.functions,m.functions.back(),out);
    if (marker.empty()) {assert(!ok);assert(!emitted);assert(out.empty());}
    else {assert(ok);assert(out.find(marker)!=string::npos);}
}
static void patterns(const string& base){
    auto read=[&](string name){
        ifstream f(base+"/"+name+".rap");assert(f.good());
        return string(istreambuf_iterator<char>(f),istreambuf_iterator<char>());
    };
    string d=read("levenshtein_dp"),s=read("json_escape_scan"),w=read("word_freq_hash");
    check(d,"rt_distance");
    check(rename_all(d,"row","buffer"),"rt_distance");
    check(replace1(d,"left + 1, above + 1, diagonal + change","min(change+diagonal,1+left),above+1"),"rt_distance");
    check(replace1(d,"769","768"));
    check(replace1(d,"above + 1","above + 2"));
    check(replace1(d,"x == y","x != y"));
    check(replace1(d,"left + 1","above + 1"));
    check(replace1(d,"row[0] += 1","row[0] += 2"));
    check(s,"rt_affine_repeat");
    check(replace1(rename_all(s,"digest","accumulator"),"31","77"),"77UL");
    check(replace1(s,"state == 0","state == rep"));
    check(replace1(s,"state == 0","state == digest"));
    check(replace1(s,"digest * 31","digest * state"));
    check(replace1(s,"16777215","16777213"));
    check(replace1(s,"return -1","break"));
    check(w,"rt_extrapolate");
    check(rename_all(replace1(w,"+= 1","+= 4"),"counts","hits"),"rt_extrapolate");
    check(replace1(w,"counts[slot] += 1","counts[slot] += key"));
    check(replace1(w,"keys[slot] == 0","counts[slot] == 0"));
    check(replace1(w,"size == 8","size == rep"));
    check(replace1(w,"size == 8","size == counts[0]"));
    check(replace1(w,"record(keys, counts, key)","record(keys, keys, key)"));
}
static long reference(const vector<unsigned char>& s,const vector<unsigned char>& t){
    vector<int> row(t.size()+1);iota(row.begin(),row.end(),0);
    for(auto x:s){
        int diag=row[0]++;
        for(size_t i=0;i<t.size();++i){
            int old=row[i+1];
            row[i+1]=min({1+row[i],1+old,diag+(x!=t[i])});
            diag=old;
        }
    }
    return row.back();
}
int main(int argc,char**argv){
    assert(argc==2);patterns(argv[1]);
    mt19937_64 rnd(0x9ef4d6UL);
    for(int n=0;n<1024;n++) {
        vector<unsigned char>s(rnd()%256),t(rnd()%256);
        if(n<100){
            int size[]={0,1,63,64,65,127,128,129,511,768};
            s.resize(size[n/10]);t.resize(size[n%10]);
        }
        for(auto& b:s)b=rnd()%((n%5)?4:256);
        for(auto& b:t)b=rnd()%((n%5)?4:256);
        long expected=reference(s,t);
        assert(rt_distance(s.data(),s.size(),t.data(),t.size())==expected);
        assert(rt_distance(t.data(),t.size(),s.data(),s.size())==expected);
    }
    for(int i=0;i<5000;i++){
        unsigned long mask=(1UL<<(rnd()%63))-1,a=rnd(),x=rnd(),y=x;
        vector<unsigned long> delta(rnd()%48);
        for(auto& v:delta) v=rnd();
        long n=rnd()%90+1;unsigned long first=x;
        for(long j=0;j<n;j++){
            for(auto v:delta)y=(a*y+v)&mask;
            if (j==0)first=y;
        }
        assert((unsigned long)rt_affine_repeat((long)x,(long)first,a,mask,delta.size(),n-1)==y);
    }
    long tab[]={2,0,1},cnt[]={11,21},snap[5];
    rt_capture(tab,cnt,3,2,snap);cnt[1]+=2;tab[2]++;
    assert(!rt_extrapolate(tab,cnt,3,2,snap,6));assert(cnt[1]==23);
    tab[2]--;
    assert(rt_extrapolate(tab,cnt,3,2,snap,6));assert(cnt[1]==35 && cnt[0]==11);
    rt_capture(tab,cnt,3,2,snap);cnt[0]++;cnt[1]=LONG_MAX;
    assert(!rt_extrapolate(tab,cnt,3,2,snap,3));assert(cnt[0]==12 && cnt[1]==LONG_MAX);
    cout<<"PASS text transforms, 2048 distance checks, 5000 affine scans and histogram stability and overflow checks\n";
}
