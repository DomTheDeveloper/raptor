#pragma once
#include "inflate.h"
#include <immintrin.h>
// Sub reconstructs each byte by a prefix sum modulo 256. Carry the final
// value of a block across the boundary. Never read into the next row.
static void unfilter_sub(U *p,unsigned w){
    unsigned i=0;
    __m128i carry=_mm_setzero_si128();
    for(;i+16<=w;i+=16){
        __m128i x=_mm_loadu_si128((const __m128i*)(p+i));
        x=_mm_add_epi8(x,_mm_slli_si128(x,1));
        x=_mm_add_epi8(x,_mm_slli_si128(x,2));
        x=_mm_add_epi8(x,_mm_slli_si128(x,4));
        x=_mm_add_epi8(x,_mm_slli_si128(x,8));
        x=_mm_add_epi8(x,carry);
        _mm_storeu_si128((__m128i*)(p+i),x);
        carry=_mm_shuffle_epi8(x,_mm_set1_epi8(15));
    }
    U last=(U)_mm_cvtsi128_si32(carry);
    for(;i<w;i++)p[i]=last=(U)(last+p[i]);
}
// Speculate only on complete, independent, single-image grayscale packets.
// Unsupported filters/chunks or an invalid stream restart the ordinary decoder.
// No digest is published before every packet has passed.
struct Scratch {
    struct libdeflate_decompressor *dec;
    U *rows[2];
};
static int unpack_plane(struct Scratch*s,struct PacketInfo v,unsigned slot,U *packed){
    const unsigned w=cfg.first,h=cfg.second,stride=w+1;
    const size_t raw=(size_t)stride*h;
    if(v.size<45||v.size>(1<<24)||!v.data||v.flags!=1)return 0;
    const U *p=v.data;
    if(memcmp(p,"\211PNG\r\n\032\n",8))return 0;
    size_t n=v.size-8,used=0;p+=8;
    int header=0,phys=0,done=0;
    while(n>=12){
        uint32_t len=be32(p);
        if(len>n-12||libdeflate_crc32(0,p+4,len+4)!=be32(p+len+8))return 0;
        const U *data=p+8;
        if(!header){
            if(memcmp(p+4,"IHDR",4)||len!=13||be32(data)!=w||be32(data+4)!=h||
               memcmp(data+8,"\010\0\0\0\0",5))return 0;
            header=1;
        }else if(!memcmp(p+4,"IDAT",4)){
            if(!len||used+len>raw)return 0;
            // A writable packet owns its bytes. The packed prefix ends
            // before the next chunk, but can overlap this payload.
            memmove(packed+used,data,len);used+=len;
        }else if(!memcmp(p+4,"pHYs",4)){
            if(phys++||used||len!=9||data[8]>1)return 0;
        }else if(!memcmp(p+4,"IEND",4)){
            if(len||n!=12||!used)return 0;
            done=1;break;
        }else return 0;
        n-=len+12;p+=len+12;
    }
    U *out=s->rows[slot];
    size_t read=0,written=0;
    if(!done||libdeflate_zlib_decompress_ex(s->dec,packed,used,out,raw,&read,&written)||
       read!=used||written!=raw)return 0;
    for(unsigned y=0;y<h;y++){
        U *row=out+(size_t)y*stride;
        if(row[0]==1)unfilter_sub(row+1,w);
        else if(row[0]==2){
            if(y){
                U *prev=row-stride;
                unsigned x=1;
                for(;x+63<=w;x+=64){
                    __m512i a=_mm512_loadu_si512(row+x);
                    __m512i b=_mm512_loadu_si512(prev+x);
                    _mm512_storeu_si512(row+x,_mm512_add_epi8(a,b));
                }
                for(;x<=w;x++)row[x]=(U)(row[x]+prev[x]);
            }
        }else if(row[0])return 0;
    }
    return 1;
}
static int gray_packet(struct Scratch*s,struct PacketInfo v,unsigned slot){
    return unpack_plane(s,v,slot,v.data);
}
#define LIMIT 256
#include "parallel.h"
#include "scratch.h"
// Spare workers can decode independent input planes, then consume the
// two independent digest streams after the checked transform barrier.
struct PlaneTask {
    struct Scratch scratch;
    struct PacketInfo info;
    U *hash;
    int failed;
};
static void decode_plane(void *arg){
    struct PlaneTask *t=arg;
    t->failed=!gray_packet(&t->scratch,t->info,0);
}
static void hash_plane(void *arg){
    struct PlaneTask *t=arg;
    EVP_MD_CTX *md=EVP_MD_CTX_new();
    t->failed=1;
    if(!md||!EVP_DigestInit_ex(md,EVP_sha256(),NULL))goto done;
    U *p=t->scratch.rows[0];
    for(unsigned y=0;y<cfg.second;y++,p+=cfg.first+1)
        if(!EVP_DigestUpdate(md,p+1,cfg.first))goto done;
    unsigned len;
    t->failed=!EVP_DigestFinal_ex(md,t->hash,&len)||len!=32;
done:
    EVP_MD_CTX_free(md);
}
struct DecodeJob {
    struct Worker helper;
    struct Worker worker;
    struct Scratch scratch;
    Packet *input[2];
    U (*hashes)[32];
    int failed;
    U *saved;
    size_t capacity;
    int sizes[2];
    U digest[2][32];
};
// The checked graph and the digest depend only on the ordered pair.
// Compare all bytes before gray_packet compacts either writable packet.
// Keep at most one successful pair per worker within this invocation.
static int replay(struct DecodeJob *j,const struct PacketInfo v[2]){
    if(!(cfg.policy&RP_REUSE))return 0;
    for(int i=0;i<2;i++)
        if(v[i].flags!=1||!v[i].data||v[i].size<45||v[i].size>(512<<10))return 0;
    size_t size=(size_t)v[0].size+v[1].size;
    if(j->sizes[0]==v[0].size&&j->sizes[1]==v[1].size&&
       !memcmp(j->saved,v[0].data,v[0].size)&&
       !memcmp(j->saved+v[0].size,v[1].data,v[1].size)){
        memcpy(j->hashes,j->digest,sizeof j->digest);
        return 1;
    }
    if(size>j->capacity){
        U *p=realloc(j->saved,size);
        if(!p)return 0;
        j->saved=p;j->capacity=size;
    }
    j->sizes[0]=0;
    memcpy(j->saved,v[0].data,v[0].size);
    memcpy(j->saved+v[0].size,v[1].data,v[1].size);
    return -1; // candidate, commit only after both decodes and the sink
}
static void decode_pair(void *arg){
    struct DecodeJob *j=arg;
    struct FrameInfo v[2]={0};
    struct PacketInfo info[2];
    for(int i=0;i<2;i++)memcpy(&info[i],j->input[i],sizeof info[i]);
    int reuse=replay(j,info);
    if(reuse>0){j->failed=0;return;}
    j->failed=1;
    if(j->helper.active){
        struct PlaneTask a={.scratch=j->scratch,.info=info[0],.hash=j->hashes[cfg.reverse]};
        struct PlaneTask b={.info=info[1],.hash=j->hashes[1-cfg.reverse]};
        b.scratch.rows[0]=j->scratch.rows[1];
        b.scratch.dec=libdeflate_alloc_decompressor();
        if(!b.scratch.dec)return;
        submit(&j->helper,decode_plane,&b);
        decode_plane(&a);
        finish(&j->helper);
        libdeflate_free_decompressor(b.scratch.dec);
        if(a.failed||b.failed)return;
        for(unsigned y=0;y<cfg.second;y++){
            size_t at=(size_t)y*(cfg.first+1)+1;
            if(raptor_inplace(j->scratch.rows[0]+at,j->scratch.rows[1]+at,cfg.first))return;
        }
        submit(&j->helper,hash_plane,&b);
        hash_plane(&a);
        finish(&j->helper);
        j->failed=a.failed||b.failed;
        return;
    }
    for(int i=0;i<2;i++){
        if(!gray_packet(&j->scratch,info[i],i))return;
        v[i].data[0]=j->scratch.rows[i]+1;
        v[i].linesize[0]=cfg.first+1;
    }
    // Each pair writes its own two result slots. Only the main thread
    // publishes them, in presentation order, after all jobs succeed.
    j->failed=pair(v,j->hashes)!=0;
    if(!j->failed&&reuse<0){
        for(int i=0;i<2;i++)j->sizes[i]=info[i].size;
        memcpy(j->digest,j->hashes,sizeof j->digest);
    }
}
static unsigned fast_frames(Format *fmt,int idx,Packet *packet,U hashes[][32]){
    const size_t raw=(size_t)(cfg.first+1)*cfg.second;
    if(raw<65536||raw>(1<<24)||getenv("RAPTOR_SMALL"))return 0;
    struct DecodeJob jobs[MAX_JOBS]={0};
    unsigned n=raw>=(1<<20)?parallelism():1;
    while(n>1 && 2*raw*n>(48u<<20))n--;
    unsigned count=0,answer=0;
    // Stage at most half the available lanes in pairs. Once another
    // packet arrives, resume the usual streaming pair schedule.
    unsigned hold=(cfg.policy&RP_PLANES)?parallelism()/2:0;
    if(hold>n)hold=n;
    for(;;){
        int rc=av_read_frame(fmt,packet);
        if(rc==AV_END){
            if(!count||(count&1))break;
            if(hold){
                for(unsigned i=0;i<count/2;i++){
                    launch(&jobs[i].helper);
                    submit(&jobs[i].worker,decode_pair,jobs+i);
                }
            }
            answer=count;break;
        }
        if(rc<0)break;
        struct PacketInfo info;memcpy(&info,packet,sizeof info);
        if(info.index!=idx){av_packet_unref(packet);continue;}
        if(count>=LIMIT||info.size<45||info.size>(1<<24)||av_packet_make_writable(packet)<0)break;
        if(hold&&count==2*hold){
            if(hold<n)launch(&jobs[hold-1].worker);
            for(unsigned i=0;i<hold;i++)submit(&jobs[i].worker,decode_pair,jobs+i);
            hold=0;
        }
        unsigned slot=(count/2)%n;
        struct DecodeJob *j=&jobs[slot];
        if(!(count&1)){
            finish(&j->worker);
            if(j->failed)break;
            if(!j->scratch.dec){
                j->scratch.dec=libdeflate_alloc_decompressor();
                if(!j->scratch.dec)goto cleanup;
                for(int k=0;k<2;k++){
                    j->scratch.rows[k]=scratch_alloc(raw);
                    j->input[k]=av_packet_alloc();
                    if(!j->input[k]||!j->scratch.rows[k])goto cleanup;
                }
                // Keep the caller as the final lane for either schedule.
                if(slot+1<(hold?hold:n))launch(&j->worker);
            }
            j->hashes=hashes+count;
        }
        Packet *dst=j->input[count&1];
        av_packet_unref(dst);
        av_packet_move_ref(dst,packet);
        if(++count%2==0&&!hold)submit(&j->worker,decode_pair,j);
    }
cleanup:
    av_packet_unref(packet);
    for(unsigned i=0;i<n;i++){
        struct DecodeJob *j=&jobs[i];
        shutdown_worker(&j->worker);
        shutdown_worker(&j->helper);
        if(j->failed)answer=0;
        for(int k=0;k<2;k++){
            av_packet_free(&j->input[k]);
            free(j->scratch.rows[k]);
        }
        free(j->saved);
        if(j->scratch.dec)libdeflate_free_decompressor(j->scratch.dec);
    }
    return answer;
}
