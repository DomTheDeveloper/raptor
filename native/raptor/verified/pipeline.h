#pragma once
#include "io/contract.h"
#include <sstream>
// Lower a linear source -> transform -> sink declaration into a typed
// plan. The ordinary frontend checks the RAPTOR portion of the same file.
struct Pipeline {
    Schedule schedule{};
    string adapter,fn;
    vector<string> libs;
    bool reduction=false;
    void parse(string& src){
        size_t start=src.find("\npipeline:\n");
        need(start!=string::npos,"missing pipeline block");
        istringstream input(src.substr(start+11));src.resize(start+1);
        auto row=[&](){
            string line;
            need(bool(getline(input,line))&&line.size()<=384&&line.compare(0,4,"    ")==0,"expected indented pipeline stage");
            istringstream in(line);vector<string> words;string w;
            while(in>>w)words.push_back(w);
            need(!words.empty(),"empty stage");return words;
        };
        auto number=[](const string& s,unsigned limit){
            need(!s.empty()&&s.size()<=8&&s.find_first_not_of("0123456789")==string::npos,"expected integer");
            unsigned n=stoul(s);need(n>0&&n<=limit,"pipeline bound out of range");return n;
        };
        auto requireRow=[&](vector<string> v){need(row()==v,"mismatched stages");};
        auto source=row();
        if(source[0]=="scan"){
            need(source.size()==6&&source[1]=="sqlite","expected table, key and two blobs");
            for(int i=2;i<6;i++)need(ident(source[i])&&source[i].size()<=48,"invalid SQL identifier");
            // Use bracket-quoted identifiers. A missing column must fail,
            // even on SQLite builds with double-quoted strings enabled.
            string q="SELECT ["+source[3]+"],["+source[4]+"],["+source[5]+"] FROM ["+source[2]+"]";
            need(q.size()<sizeof schedule.query,"query too long");
            memcpy(schedule.query,q.c_str(),q.size()+1);
            reduction=true;adapter="sql";
        }else{
            if(source[0]=="decode"){
                need(source.size()==4&&source[1]=="png_gray8","expected gray8 PNG video");
                schedule.first=number(source[2],8192);schedule.second=number(source[3],8192);
                adapter="av";
                libs={"-ldl","-lcrypto","-l:libdeflate.so.0"};
            }else{
                need(source.size()==3&&source[0]=="inflate"&&source[1]=="gzip","expected compressed block source");
                schedule.first=number(source[2],262144);adapter="gz";libs={"-lz"};
            }
            requireRow({"pairs"});
        }
        auto apply=row();
        need(apply.size()==2&&apply[0]=="apply"&&ident(apply[1]),"expected map function");
        fn=apply[1];
        if(reduction){
            auto group=row();
            need(group.size()==2&&group[0]=="sum_by_key","expected sum_by_key");
            schedule.first=number(group[1],65536);
            auto rank=row();
            need(rank.size()==2&&rank[0]=="rank"&&(rank[1]=="ascending"||rank[1]=="descending"),"expected rank");
            schedule.reverse=rank[1]=="descending";
            requireRow({"rows"});
        }else{
            auto planes=row();
            need(planes==vector<string>{"planes","1","0"}||planes==vector<string>{"planes","0","1"},"expected a permutation");
            schedule.reverse=planes[1]=="1";
            if(adapter=="av"){
                requireRow({"framehash","sha256"});
                // Group complete rows. The final tile can be smaller.
                schedule.tile=(262144/schedule.first)*schedule.first;
            }else{
                auto sink=row();
                need(sink.size()==3&&sink[0]=="deflate"&&(sink[1]=="gzip"||sink[1]=="fastgzip"||sink[1]=="members"),"expected gzip output");
                schedule.second=number(sink[2],9);
                // Keep one complete plane, inflate the second into a rolling tile.
                if(sink[1]=="members"){
                    adapter="members";libs={"-lz","-l:libdeflate.so.0"};
                    schedule.tile=schedule.first;
                }else{
                    if(sink[1]=="fastgzip"){
                        adapter="fastgz";libs={"-lz","-l:libdeflate.so.0"};
                    }
                    schedule.tile=min(schedule.first,65536u);
                }
            }
        }
        string extra;need(!(input>>extra),"trailing pipeline stages");
    }
    void validate(const Module& m,const Plan& plan)const{
        need(m.functions.size()>=2&&m.functions[m.functions.size()-2].name==fn,"pipeline function mismatch");
        need(plan.mode==(reduction?Plan::Fold:Plan::InPlace),"incompatible transform and consumer");
    }
    void link(const string& root,const string& obj,const string& target,bool specialize=false)const{
        string dir=root+"/io/";
        int fd=memfd_create("raptor-pipeline",0);need(fd>=0,"no object staging fd");
        writeFd(fd,obj);need(lseek(fd,0,SEEK_SET)==0,"seek failed");
        string temp=target+".XXXXXX";
        int out=mkstemp(temp.data());need(out>=0,"cannot create output");close(out);
        vector<string> args={"gcc","-Wl,--gc-sections","-pthread"};
        string input="/proc/self/fd/"+to_string(fd);
        if(specialize){
            args.insert(args.end(),{"-std=gnu11","-O3","-march=native","-fPIC","-fwrapv",
                "-ffunction-sections","-fdata-sections","-I"+dir,"-I"+root+"/../../upstream",
                "-x","c",input,"-x","none","-s",
                "-Wl,--build-id=none,--rosegment,-z,nosectionheader,-z,pack-relative-relocs"});
            if(adapter=="gzword")args.insert(args.end(),{"-DHAVE_HIDDEN","-fvisibility=hidden",
                "-DRP_FAST_CRC",dir+"word-zutil.o",dir+"queue_trees.o","-l:libdeflate.so.0"});
        }else args.insert(args.end(),{dir+adapter+".o",input});
        if(reduction)args.insert(args.end(),{dir+"sqlite3.o","-lm","-ldl","-pthread"});
        args.insert(args.end(),libs.begin(),libs.end());args.insert(args.end(),{"-o",temp});
        vector<char*> argv;for(auto& a:args)argv.push_back(a.data());argv.push_back(nullptr);
        pid_t pid=fork();
        if(!pid){execvp("gcc",argv.data());_exit(125);}
        close(fd);int status=0;pid_t done=-1;
        if(pid>0)do{done=waitpid(pid,&status,0);}while(done<0&&errno==EINTR);
        if(pid<=0||done!=pid||!WIFEXITED(status)||WEXITSTATUS(status)||chmod(temp.c_str(),0700)||rename(temp.c_str(),target.c_str())){
            unlink(temp.c_str());throw runtime_error("pipeline link failed");
        }
    }
};
