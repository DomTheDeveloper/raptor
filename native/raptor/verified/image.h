#pragma once
// Installed with the compiler. Like adapter objects, images must be trusted.
// The digest protects against accidental damage, not malicious replacement.
static bool emitImage(const string& root,const Pipeline& flow,const Plan& plan,const string& target){
    if(getenv("RAPTOR_FULL_LINK"))return false;
    const string file=root+"/io/"+flow.adapter+".rti";
    int fd=open(file.c_str(),O_RDONLY|O_CLOEXEC|O_NOFOLLOW);
    if(fd<0&&errno==ENOENT)return false;
    need(fd>=0,"cannot read runtime image");
    string image=readFd(fd,16u<<20);close(fd);
    constexpr size_t head=24;
    need(image.size()>=head+sizeof(Elf64_Ehdr)+32&&image.compare(0,8,"RIMAGE02")==0&&
         image.substr(8,8)==string(flow.adapter).append(8-flow.adapter.size(),'\0'),"wrong runtime image");
    size_t end=image.size()-32;
    unsigned char hash[32];
    need(SHA256((const unsigned char*)image.data(),end,hash)&&!memcmp(hash,image.data()+end,32),
         "damaged runtime image");
    need(!image.compare(head,6,"\177ELF\2\1"),"wrong runtime format");
    auto region=[&](int field,size_t size,unsigned char fill){
        uint32_t off;memcpy(&off,image.data()+field,sizeof off);
        size_t at=head+off;
        need(at+size<=end&&image.compare(at,size,string(size,char(fill)))==0,"bad image layout");
        return at;
    };
    size_t body=region(16,320,0xcc),config=region(20,sizeof(Schedule),0xa7);
    string code=X86{}.run(plan);
    need(code.size()<=320,"oversized kernel");
    memcpy(image.data()+body,code.data(),code.size());
    memcpy(image.data()+config,&flow.schedule,sizeof(Schedule));
    string temp=target+".XXXXXX";
    fd=mkstemp(temp.data());need(fd>=0,"cannot create output");
    try{
        for(size_t i=head;i<end;){
            auto n=write(fd,image.data()+i,end-i);
            if(n<0&&errno==EINTR)continue;
            need(n>0,"short write");i+=n;
        }
        need(!fchmod(fd,0700),"mode failed");
        int rc=close(fd);fd=-1;
        need(!rc&&!rename(temp.c_str(),target.c_str()),"runtime installation failed");
    }catch(...){if(fd>=0)close(fd);unlink(temp.c_str());throw;}
    return true;
}
