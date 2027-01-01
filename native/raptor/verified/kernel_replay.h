#pragma once
// Fast path for a nonnegative 16-bit expression graph. Prove each slot
// fits BEFORE using narrow arithmetic. All other cases use checked long
// evaluation. The probe hash only nominates a candidate.
namespace replay {
using Lane=unsigned short;
inline bool bounded(const optimal::Program& p) {
    unsigned long top[64]={255,255};
    int n=2;
    for(auto s:p.ops){
        unsigned long a=top[s.a],b=top[s.b],z;
        switch(s.op){
        case 'c':z=s.k;break;
        case 'm':z=min(a,b);break;
        case 'M':z=max(a,b);break;
        case '+':z=a+b;break;
        case '/':if(s.b<2||p.ops[s.b-2].op!='c'||b!=2)return false;
                 z=a/2;break;
        default:return false;
        }
        if(z>65535||(p.checkedByte[n]&&z>255))return false;
        top[n++]=z;
    }
    return true;
}
inline bool nominate(const optimal::Program& p,int target,unsigned& program){
    unsigned hash=2166136261u;
    for(unsigned u:optimal::probes){
        int v=p.eval(u,target);
        if(v<0)return false;
        hash=(hash^unsigned(v))*16777619u;
    }
    auto end=std::end(optimal::index_rows);
    auto it=lower_bound(std::begin(optimal::index_rows),end,(unsigned long)hash<<32);
    if(it==end||(*it>>32)!=hash)return false;
    program=unsigned(*it);return true;
}
// Evaluate a candidate across an entire row of input pairs. Decode each
// instruction once per row. Only these nonnegative primitives use this
// evaluator; every other candidate receives the full scalar comparison.
inline bool verifyRow(unsigned code,const Lane* x,const Lane* y,const Lane* target){
    alignas(64) Lane tmp[3][256];
    const Lane* refs[5]={x,y,tmp[0],tmp[1],tmp[2]};
    int n=2;
    if(code<=1)return equal(target,target+256,refs[code]);
    for(;code;code>>=8){
        unsigned a=(code>>2)&3,b=code&3;
        if(n>=5||int(a)>=n||int(b)>=n)return false;
        auto lhs=refs[a],rhs=refs[b];
        auto z=tmp[n++-2];
        switch((code>>4)&15){
            case 1:for(int i=0;i<256;i++)z[i]=min(lhs[i],rhs[i]);break;
            case 2:for(int i=0;i<256;i++)z[i]=max(lhs[i],rhs[i]);break;
            case 3:for(int i=0;i<256;i++)z[i]=(lhs[i]+rhs[i]+1)/2;break;
            default:return false;
        }
    }
    return equal(target,target+256,refs[n-1]);
}
inline bool paired(const optimal::Program& p,int target[2],unsigned codes[2],bool ordered){
    if(!bounded(p)||!nominate(p,target[0],codes[0])||!nominate(p,target[1],codes[1]))return false;
    // Replay both outputs in a single traversal of all 65,536 pairs.
    constexpr int width=256;
    alignas(64) Lane col[64][width];
    for(int y=0;y<width;y++)col[1][y]=y;
    for(int x=0;x<width;x++){
        fill_n(col[0],width,x);
        int n=2;
        for(auto s:p.ops){
            auto a=col[s.a],b=col[s.b],z=col[n++];
            switch(s.op){
            case 'c':fill_n(z,width,Lane(s.k));break;
            case 'm':for(int y=0;y<width;y++)z[y]=min(a[y],b[y]);break;
            case 'M':for(int y=0;y<width;y++)z[y]=max(a[y],b[y]);break;
            case '+':for(int y=0;y<width;y++)z[y]=a[y]+b[y];break;
            case '/':for(int y=0;y<width;y++)z[y]=a[y]/2;break;
            default:return false;
            }
        }
        for(int j=0;j<2;j++)
            if(!verifyRow(codes[j],col[0],col[1],col[target[j]]))return false;
        if(ordered)for(int y=0;y<width;y++)
            if(col[target[0]][y]<col[target[1]][y])return false;
    }
    return true;
}
}
