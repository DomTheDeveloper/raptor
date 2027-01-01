#pragma once
inline string selfdir(){
    char buf[PATH_MAX];auto n=readlink("/proc/self/exe",buf,sizeof buf);
    need(n>0&&n<PATH_MAX,"cannot locate kernel compiler");string p(buf,n);
    return p.substr(0,p.rfind('/'));
}
inline string readFd(int fd,size_t limit){
    struct stat st;
    need(fstat(fd,&st)==0&&S_ISREG(st.st_mode)&&st.st_size>=0&&size_t(st.st_size)<=limit,"invalid file");
    string r(st.st_size,0);
    for(size_t i=0;i<r.size();){
        auto n=read(fd,r.data()+i,r.size()-i);need(n>0,"short read");i+=n;
    }
    return r;
}
inline string readPath(const string& path,size_t limit){
    int fd=open(path.c_str(),O_RDONLY|O_CLOEXEC);need(fd>=0,"cannot open "+path);
    auto r=readFd(fd,limit);close(fd);return r;
}
inline void writeFd(int fd,const string&s){
    for(size_t i=0;i<s.size();){
        auto n=write(fd,s.data()+i,s.size()-i);need(n>0,"write failed");i+=n;
    }
}
inline void installFile(const string& name,const string& data){
    string tmp=name+".XXXXXX";int fd=mkstemp(tmp.data());need(fd>=0,"cannot create output");
    try{writeFd(fd,data);need(close(fd)==0,"write failed");fd=-1;
        need(!rename(tmp.c_str(),name.c_str()),"cannot install object");}
    catch(...){if(fd>=0)close(fd);unlink(tmp.c_str());throw;}
}
inline void checkSource(const string& root,const string& src){
    int fd=memfd_create("raptor-input",0);need(fd>=0,"no staging fd");
    writeFd(fd,src);need(lseek(fd,0,SEEK_SET)==0,"seek failed");
    string path="/proc/self/fd/"+to_string(fd),front=root+"/../checker/validate";
    pid_t c=fork();need(c>=0,"cannot run checker");
    if(!c){
        alarm(30); // Bound checker work on pathological inputs.
        setenv("RAPTOR_PACK","legacy",1);
        execl(front.c_str(),front.c_str(),path.c_str(),(char*)nullptr);
        _exit(125);
    }
    close(fd);int s=0;
    while(waitpid(c,&s,0)<0)need(errno==EINTR,"checker wait failed");
    need(WIFEXITED(s)&&WEXITSTATUS(s)==0,"validation failed");
}
inline string digest(const string& s){
    unsigned char bytes[32];need(SHA256((const unsigned char*)s.data(),s.size(),bytes),"digest failed");
    string h;for(auto c:bytes){h+="0123456789abcdef"[c>>4];h+="0123456789abcdef"[c&15];}return h;
}
// Opt-in trusted private cache. The compiler, source and target are part of
// the key. Ignore malformed, corrupt or incompatible entries.
struct Cache{
    int dir=-1;string key;
    Cache(const string& root,const string& src){
        auto path=getenv("RAPTOR_KERNEL_CACHE");if(!path||!*path)return;
        need(*path=='/',"cache path must be absolute");
        need(!mkdir(path,0700)||errno==EEXIST,"cannot create cache");
        dir=open(path,O_DIRECTORY|O_NOFOLLOW|O_RDONLY|O_CLOEXEC);
        struct stat st;need(dir>=0&&!fstat(dir,&st)&&st.st_uid==geteuid()&&!(st.st_mode&077),"expected owner-only cache");
        key=digest("RAPTOR.opt.evex.bw.bmi2.v1"+digest(src)+digest(readPath("/proc/self/exe",16<<20))+
          digest(readPath(root+"/../checker/validate",16<<20))+digest(readPath(root+"/../checker/validate.bin",16<<20)));
    }
    ~Cache(){if(dir>=0)close(dir);}
    bool get(string& obj,string& proof){
        if(dir<0)return false;
        int fd=openat(dir,key.c_str(),O_NOFOLLOW|O_RDONLY|O_NONBLOCK|O_CLOEXEC);if(fd<0)return false;
        string r;
        try{
            struct stat st;need(!fstat(fd,&st)&&st.st_uid==geteuid()&&!(st.st_mode&077)&&st.st_nlink==1,"cache permissions");
            r=readFd(fd,1<<16);close(fd);
        }catch(...){close(fd);return false;}
        if(r.size()<128||r.substr(0,64)!=digest(key+r.substr(64)))return false;
        auto j=r.find('\n',64);if(j==string::npos||j>256||j+1>=r.size())return false;
        obj=r.substr(j+1);proof=r.substr(64,j-64);return true;
    }
    void put(const string& obj,const string& proof){
        if(dir<0)return;
        string body=proof+"\n"+obj,tmp=key+"."+to_string(getpid());
        int fd=openat(dir,tmp.c_str(),O_CREAT|O_EXCL|O_WRONLY|O_CLOEXEC|O_NOFOLLOW,0600);
        if(fd<0)return;
        try{writeFd(fd,digest(key+body)+body);
            if(!close(fd)&&!renameat(dir,tmp.c_str(),dir,key.c_str()))return;
        }catch(...){close(fd);}
        unlinkat(dir,tmp.c_str(),0);
    }
};
