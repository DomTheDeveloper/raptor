#pragma once
// Only a private fold consumes the pair through VPSADBW. Replace compare
// and exchange nodes with their operands, then prove the observed absolute
// difference equals the checked signed difference for the whole byte domain.
// Neither result can escape to a caller that observes its ordering.
static unsigned bypass_order(unsigned program,unsigned orientation){
    if(program<=1)return program;
    unsigned reg[5]={0,1},src=2,dst=2,out=0;
    for(;program;program>>=8){
        unsigned op=(program>>4)&15,a=(program>>2)&3,b=program&3;
        need(src<5&&a<src&&b<src,"invalid fold program");
        if(op==1||op==2){
            reg[src++]=reg[((op-1)^orientation)?b:a];
        }else{
            out|=((op<<4)|(reg[a]<<2)|reg[b])<<(8*(dst-2));
            reg[src++]=dst++;
        }
    }
    // If the last operation disappeared, its selected argument can be
    // an input or an earlier temporary.
    unsigned result=reg[src-1];
    if(result<=1)return result;
    return out&((1u<<(8*(result-1)))-1);
}
static void simplify_fold(Plan& plan){
    need(plan.mode==Plan::Fold,"expected reduction");
    for(unsigned order:{0u,1u}){
        Plan trial=plan;
        trial.nodes.clear();
        for(int j=0;j<2;j++)trial.intern(bypass_order(plan.programs[j],order),j);
        if(trial.nodes.size()>=plan.nodes.size())continue;
        unsigned u=0;
        for(;u<65536;u++){
            int a=optimal::candidate(trial.programs[0],u);
            int b=optimal::candidate(trial.programs[1],u);
            int x=optimal::candidate(plan.programs[0],u);
            int y=optimal::candidate(plan.programs[1],u);
            if(a<0||b<0||x<0||y<0||abs(a-b)!=x-y)break;
        }
        if(u==65536){plan=move(trial);return;}
    }
}
