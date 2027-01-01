#pragma once
// A private encoder is only selected for the checked level-one plan.
// Keep each worker's dictionary private and reset it for every member.
#ifdef RP_MEMBER_ENCODER
typedef struct rp_coder MemberCoder;
static MemberCoder *member_new(void){return new_coder();}
static void member_free(MemberCoder *c){free(c);}
static size_t member_bound(MemberCoder *c,size_t n){
    (void)c;
    return n+n/100+128+18;
}
static size_t member_encode(MemberCoder *c,U *in,unsigned n,U *out,size_t cap){
    if(cap<24)return 0;
    size_t bytes=write_job(c,in,n,out+10,cap-18,1);
    if(!bytes)return 0;
    const U header[]={31,139,8,0,0,0,0,0,4,255};
    uint32_t trailer[]={libdeflate_crc32(0,in,n),n};
    memcpy(out,header,sizeof header);
    memcpy(out+10+bytes,trailer,sizeof trailer);
    return bytes+18;
}
#else
typedef struct libdeflate_compressor MemberCoder;
static MemberCoder *member_new(void){return libdeflate_alloc_compressor(cfg.second);}
#define member_free libdeflate_free_compressor
#define member_bound libdeflate_gzip_compress_bound
#define member_encode libdeflate_gzip_compress
#endif
