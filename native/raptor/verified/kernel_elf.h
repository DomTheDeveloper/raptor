#pragma once
// System V register assignment: rdi, rsi, rdx, rcx, r8.
// Emit an ordinary relocatable ELF, with no absolute addresses.
struct X86 {
    string code;
    void emit(initializer_list<int> a){for(int c:a)code.push_back(char(c));}
    int branch(int cond){emit({15,cond,0,0,0,0});return int(code.size());}
    void bind(int j,int dest=-1){
        int d=(dest<0?int(code.size()):dest)-j;
        memcpy(code.data()+j-4,&d,4);
    }
    static constexpr int op[]={0xda,0xde,0xe0,0xdc,0xd8,0xdb,0xeb,0xef,0xfc,0xf8};
    static bool shortFold(const Plan& p){
        return p.wideFold&&p.nodes.size()<=3;
    }
    // Checked, full-width planes permit moving all vector loads
    // ahead of the first store. Replicate the same SSA graph in up to four
    // banks of eight ZMM registers, issuing independent operations together.
    void striped(const Plan& p){
        const unsigned banks=shortFold(p)?4:p.vectorStep/64;
        need(banks==2||banks==4,"invalid vector bank count");
        // Inverted EVEX register extensions for banks 0, 8, 16 and 24.
        constexpr int mem[]={0xf1,0x71,0xe1,0x61};
        constexpr int alu[]={0xf1,0x51,0xa1,0x01};
        auto moves=[&](bool store){
            for(unsigned i=0;i<banks;i++)for(int j=0;j<2;j++){
                int reg=store?p.result[j]:j;
                need(reg>=0&&reg<8,"invalid vector register");
                emit({0x62,mem[i],0x7f,0x48,store?0x7f:0x6f,(i?0x44:4)+8*reg,7-j});
                if(i)emit({int(i)});
            }
        };
        moves(false);
        int dst=2;
        for(auto [k,a,b]:p.nodes){
            need(k>=0&&k<10&&a>=0&&b>=0&&a<dst&&b<dst&&dst<8,"instruction range");
            for(unsigned i=0;i<banks;i++)
                emit({0x62,alu[i],0x7d-8*a-((i&1)?64:0),i<2?0x48:0x40,op[k],0xc0+8*dst+b});
            dst++;
        }
        if(!shortFold(p)){moves(true);return;}
        // With at most three graph nodes the results occupy slots 0..4.
        // Slot 5 holds each local SAD. ZMM6 and ZMM7 hold alternating sums.
        for(int i=0;i<4;i++)
            emit({0x62,alu[i],0x7d-8*p.result[0]-((i&1)?64:0),i<2?0x48:0x40,
                  0xf6,0xe8+p.result[1]});
        for(int i=0;i<4;i++)
            emit({0x62,0xf1-i*32,(i&1)?0xc5:0xcd,0x48,0xd4,(i&1)?0xfd:0xf5});
    }
    void vectorBody(const Plan& p,bool mask,int next=0){
        int load=mask?0xc9:0x48,store=mask?0x49:0x48;
        // EVEX compressed disp8 is in 64-byte units for these vector moves.
        int mod=next?0x40:0;
        for(int j=0;j<2;j++){
            emit({0x62,0xf1,0x7f,load,0x6f,mod+4+8*j,7-j});
            if(next)emit({next});
        }
        int reg=2;
        for(auto [k,a,b]:p.nodes){
            need(k>=0&&k<10&&a>=0&&b>=0&&a<reg&&b<reg&&reg<8,"instruction range");
            emit({0x62,0xf1,0x7d-8*a,0x48,op[k],0xc0+8*reg+b});reg++;
        }
        if(p.mode==Plan::Fold){
            // Every current Optimal instruction maps (0,0) to zero. Reject
            // any later catalog extension that would bias masked-off lanes.
            need(optimal::candidate(p.programs[0],0)==optimal::candidate(p.programs[1],0),
                 "non-neutral tail");
            emit({0x62,0x71,0x7d-8*p.result[0],0x48,0xf6,0xc0+p.result[1]}); // vpsadbw
            // Independent even and odd sums break the loop-carried dependency.
            if(shortFold(p))emit({0x62,0xd1,0xcd,0x48,0xd4,0xf0});
            else if(p.wideFold&&(next&1))emit({0x62,0x51,0xad,0x48,0xd4,0xd0});
            else emit({0x62,0x51,0xb5,0x48,0xd4,0xc8}); // vpaddq
        }else{
            int base=p.mode==Plan::Map?2:7;
            for(int j=0;j<2;j++){
                emit({0x62,0xf1,0x7f,store,0x7f,mod+4+8*p.result[j],base-j});
                if(next)emit({next});
            }
        }
    }
    string run(const Plan& p){
        emit({0xf3,0x0f,0x1e,0xfa}); // endbr64
        vector<int> fail;
        if(p.mode!=Plan::Map){
            emit({0x49,0x89,0xd0,0x48,0x8d,0x42,0xff,0x48,0x3d,0xff,0xff,3,0});
            fail.push_back(branch(0x87)); // n-1 > 262143
            for(int r:{0xff,0xf6}){emit({0x48,0x85,r});fail.push_back(branch(0x84));}
            if(p.mode==Plan::InPlace){
                emit({0x4c,0x8d,0x54,0x12,0xff,0x49,0x89,0xf9,0x49,0x29,0xf1,
                      0x49,0x01,0xc1,0x4d,0x39,0xd1});
                fail.push_back(branch(0x82));
            }else if(shortFold(p))emit({0x62,0xf1,0x4d,0x48,0xef,0xf6});
            else emit({0x62,0x51,0x35,0x48,0xef,0xc9}); // clear sum
        }else{
            emit({0x49,0x8d,0x40,0xff,0x48,0x3d,0xff,0xff,3,0});
            fail.push_back(branch(0x87));
            for(int r:{0xff,0xf6,0xd2,0xc9}){emit({0x48,0x85,r});fail.push_back(branch(0x84));}
            // Overlap iff unsigned(delta+n-1) < 2*n-1, for valid spans.
            emit({0x4f,0x8d,0x54,0x00,0xff});
            for(int i=0;i<2;i++)for(int j=0;j<2+i;j++){
                emit({0x49,0x89,i?0xc9:0xd1,0x49,0x29,j==0?0xf9:j==1?0xf1:0xd1,
                      0x4f,0x8d,0x4c,1,0xff,0x4d,0x39,0xd1});
                fail.push_back(branch(0x82));
            }
        }
        if(p.vectorStep){
            // Retain null, length, alias and divisibility checks. The
            // unrestricted kernel and irregular tails use the general loop.
            need(p.mode==Plan::InPlace&&(p.vectorStep==64||p.vectorStep==128||p.vectorStep==256),"bad vector step");
            emit({0xf6,0xc2,int(p.vectorStep-1)}); // test dl,step-1
            fail.push_back(branch(0x85));
            emit({0x31,0xc0});
            while(code.size()%32)emit({0x90});
            int start=code.size();
            if(p.vectorStep==64)vectorBody(p,false);
            else striped(p);
            if(p.vectorStep==256){
                emit({0x48,0x05,0,1,0,0}); // add rax,256
            }else if(p.vectorStep==128){
                emit({0x48,0x83,0xe8,0x80}); // sub rax,-128
            }else emit({0x48,0x83,0xc0,64});
            emit({0x4c,0x39,0xc0}); // cmp rax,r8
            bind(branch(0x85),start);
            emit({0xc5,0xf8,0x77,0x31,0xc0,0xc3});
            for(int j:fail)bind(j);
            emit({0x48,0xc7,0xc0,255,255,255,255,0xc3});
            return code;
        }
        // Short reduction graphs fit four vectors in a 448-byte slot.
        // Remainders are at most 255, so the low-byte index of BZHI
        // saturates to all ones for every remaining full vector.
        const bool quad=shortFold(p);
        need(!p.wideFold||p.mode==Plan::Fold,"invalid reduction");
        emit({0x31,0xc0});
        if(quad)emit({0x62,0xf1,0x45,0x48,0xef,0xff});
        else if(p.wideFold)emit({0x62,0x51,0x2d,0x48,0xef,0xd2});
        if(quad)emit({0x49,0x81,0xf8,0,1,0,0});
        else if(p.wideFold)emit({0x49,0x81,0xf8,128,0,0,0});
        else emit({0x49,0x83,0xf8,0x40});
        int tail=branch(0x82),loop=code.size();
        if(p.mode!=Plan::Map){
            while(code.size()%16)emit({0x90});
            loop=code.size();
        }
        if(quad){
            striped(p);
            emit({0x48,0x05,0,1,0,0,0x49,0x81,0xe8,0,1,0,0,0x49,0x81,0xf8,0,1,0,0});
        }else if(p.wideFold){
            vectorBody(p,false);
            vectorBody(p,false,1);
            emit({0x48,0x83,0xe8,128,0x49,0x83,0xc0,128,0x49,0x81,0xf8,128,0,0,0});
        }else{
            vectorBody(p,false);
            emit({0x48,0x83,0xc0,64,0x49,0x83,0xe8,64,0x49,0x83,0xf8,64});
        }
        bind(branch(0x83),loop);bind(tail);
        emit({0x4d,0x85,0xc0});int done=branch(0x84),partial=code.size();
        emit({0x49,0xc7,0xc1,255,255,255,255,0xc4,0x42,0xb8,0xf5,0xc9,0xc4,0xc1,0xfb,0x92,0xc9});
        vectorBody(p,true);
        if(p.wideFold){
            emit({0x48,0x83,0xc0,64,0x49,0x83,0xe8,64});
            bind(branch(0x87),partial); // unsigned remaining > 64 before subtraction
        }
        bind(done);
        if(p.mode==Plan::Fold){
            // Each byte contributes at most 255. Even the full 262144-byte
            // sum fits in 26 bits, so regrouping cannot overflow a lane.
            if(quad)emit({0x62,0x71,0xcd,0x48,0xd4,0xcf});
            else if(p.wideFold)emit({0x62,0x51,0xb5,0x48,0xd4,0xca});
            // Horizontal sum of eight 64-bit lanes, returning in rax.
            emit({0x62,0x53,0xfd,0x48,0x3b,0xc8,1,0xc4,0xc1,0x3d,0xd4,0xc9,
                  0xc4,0xe3,0x7d,0x39,0xc8,1,0xc5,0xf9,0xd4,0xc1,
                  0xc5,0xf1,0x73,0xd8,8,0xc5,0xf9,0xd4,0xc1,
                  0xc4,0xe1,0xf9,0x7e,0xc0,0xc5,0xf8,0x77,0xc3});
        }else emit({0xc5,0xf8,0x77,0x31,0xc0,0xc3});
        for(int j:fail)bind(j);
        if(p.mode==Plan::Map)emit({0xb8,1,0,0,0,0xc3});
        else emit({0x48,0xc7,0xc0,255,255,255,255,0xc3});
        return code;
    }
};
inline string object(const Plan& p,const Schedule* config=nullptr){
    string code=X86{}.run(p),s(sizeof(Elf64_Ehdr),0),str(1,0);
    auto add=[&](string name){auto i=str.size();str+=name;str+='\0';return i;};
    Elf64_Shdr h[6]={};Elf64_Sym syms[3]={};
    h[1].sh_name=add(".text");h[1].sh_type=SHT_PROGBITS;h[1].sh_flags=SHF_ALLOC|SHF_EXECINSTR;
    h[1].sh_offset=s.size();h[1].sh_size=code.size();h[1].sh_addralign=32;s+=code;
    h[2].sh_name=add(".note.GNU-stack");h[2].sh_type=SHT_PROGBITS;h[2].sh_offset=s.size();h[2].sh_addralign=1;
    h[3].sh_name=add(".symtab");h[3].sh_type=SHT_SYMTAB;h[3].sh_entsize=sizeof(Elf64_Sym);
    h[3].sh_link=4;h[3].sh_info=1;h[3].sh_addralign=8;
    h[4].sh_name=add(".strtab");h[4].sh_type=SHT_STRTAB;h[4].sh_addralign=1;
    syms[1].st_name=add(p.mode==Plan::Map?"raptor_kernel":p.mode==Plan::Fold?"raptor_fold":"raptor_inplace");syms[1].st_info=ELF64_ST_INFO(STB_GLOBAL,STT_FUNC);
    syms[1].st_shndx=1;syms[1].st_size=code.size();
    while(s.size()%8)s+='\0';
    if(config){
        h[5].sh_name=add(".rodata");h[5].sh_type=SHT_PROGBITS;h[5].sh_flags=SHF_ALLOC;
        h[5].sh_offset=s.size();h[5].sh_size=sizeof *config;h[5].sh_addralign=8;
        s.append((const char*)config,sizeof *config);
        syms[2].st_name=add("raptor_schedule");syms[2].st_info=ELF64_ST_INFO(STB_GLOBAL,STT_OBJECT);
        syms[2].st_shndx=5;syms[2].st_size=sizeof *config;
    }
    h[3].sh_offset=s.size();h[3].sh_size=(config?3:2)*sizeof *syms;s.append((const char*)syms,h[3].sh_size);
    h[4].sh_offset=s.size();h[4].sh_size=str.size();s+=str;
    while(s.size()%8)s+='\0';
    Elf64_Ehdr hdr={};memcpy(hdr.e_ident,ELFMAG,SELFMAG);
    hdr.e_ident[EI_CLASS]=ELFCLASS64;hdr.e_ident[EI_DATA]=ELFDATA2LSB;hdr.e_ident[EI_VERSION]=EV_CURRENT;
    hdr.e_machine=EM_X86_64;hdr.e_version=EV_CURRENT;hdr.e_type=ET_REL;hdr.e_ehsize=sizeof hdr;
    hdr.e_shoff=s.size();hdr.e_shentsize=sizeof(Elf64_Shdr);hdr.e_shnum=config?6:5;hdr.e_shstrndx=4;
    memcpy(s.data(),&hdr,sizeof hdr);s.append((const char*)h,hdr.e_shnum*sizeof(Elf64_Shdr));return s;
}
