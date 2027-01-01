#define _GNU_SOURCE
#include "contract.h"
#include "avprefix.h"
#include <stdio.h>
#include <string.h>
#include <errno.h>
#include <openssl/evp.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
#define cfg raptor_schedule
// Only a local regular file is accepted. Use the Matroska demuxer explicitly.

static int pair(struct FrameInfo v[2],U out[][32]){
    const unsigned w=cfg.first,h=cfg.second;
    EVP_MD_CTX *md[2]={EVP_MD_CTX_new(),EVP_MD_CTX_new()};
    int ok=0;
    for(int i=0;i<2;i++)if(!md[i]||!EVP_DigestInit_ex(md[i],EVP_sha256(),NULL))goto done;
    unsigned rows=(v[0].linesize[0]==(int)w&&v[1].linesize[0]==(int)w)?cfg.tile/w:1;
    for(unsigned y=0;y<h;y+=rows){
        U *p=v[0].data[0]+(size_t)y*v[0].linesize[0],*q=v[1].data[0]+(size_t)y*v[1].linesize[0];
        unsigned n=(h-y<rows?h-y:rows)*w;
        if(raptor_inplace(p,q,n)||!EVP_DigestUpdate(md[0],p,n)||!EVP_DigestUpdate(md[1],q,n))goto done;
    }
    for(unsigned i=0;i<2;i++){
        unsigned len=0;
        if(!EVP_DigestFinal_ex(md[i^cfg.reverse],out[i],&len)||len!=32)goto done;
    }
    ok=1;
done:
    EVP_MD_CTX_free(md[0]);EVP_MD_CTX_free(md[1]);return ok?0:-1;
}
static void print_hash(unsigned ordinal,U sum[32]){
    unsigned w=cfg.first,h=cfg.second,len=32;
        printf("0, %10u, %10u, %8d, %8u, ",ordinal,ordinal,1,w*h);
        for(unsigned j=0;j<len;j++)printf("%02x",sum[j]);
        putchar('\n');
}
static int ordinary_pair(Frame **frames,unsigned ordinal,int gray){
    struct FrameInfo v[2];U hashes[2][32];
    const unsigned w=cfg.first,h=cfg.second;
    for(int i=0;i<2;i++){
        if(av_frame_make_writable(frames[i])<0)return -1;
        memcpy(&v[i],frames[i],sizeof(v[i]));
        if(v[i].width!=(int)w||v[i].height!=(int)h||v[i].format!=gray||
            v[i].linesize[0]<(int)w||!v[i].data[0])return -1;
    }
    if(pair(v,hashes))return -1;
    for(unsigned i=0;i<2;i++)print_hash(ordinal+i,hashes[i]);
    return 0;
}
#include "png.h"
#include "lookahead.h"
static int process_video(const char *path,int cold){
    int fd=open(path,O_RDONLY|O_NONBLOCK|O_CLOEXEC);struct stat st;
    if(fd<0)return 2;
    if(fstat(fd,&st)||!S_ISREG(st.st_mode)){close(fd);return 2;}
    U hashes[LIMIT][32];unsigned fast=0;
    struct Preview preview={0};
    if(cold)start_preview(&preview,fd,st.st_size,hashes);
    if(!load_video()){discard_preview(&preview);close(fd);return 2;}
    char file[64];snprintf(file,sizeof(file),"/proc/self/fd/%d",fd);
    Format *fmt=NULL;const Codec *codec=NULL;Decoder*dec=NULL;
    Packet*packet=av_packet_alloc();Frame *frames[2]={av_frame_alloc(),av_frame_alloc()};
    int result=3,gray=av_get_pix_fmt("gray");
    const void* mkv=av_find_input_format("matroska");
    int attempt=!getenv("RAPTOR_SMALL")&&((size_t)cfg.first+1)*cfg.second>=65536&&
        ((size_t)cfg.first+1)*cfg.second<=(1<<24);
retry:
    if(!packet||!frames[0]||!frames[1]||!mkv||gray<0||avformat_open_input(&fmt,file,mkv,NULL)<0)goto done;
    int idx=av_find_best_stream(fmt,0,-1,-1,&codec,0);
    if(idx<0||!codec||codec!=avcodec_find_decoder_by_name("png"))goto done;
    if(preview.lanes){
        if(verify_preview(&preview,fmt,idx,packet))fast=preview.count;
        discard_preview(&preview);
        if(!fast){
            avformat_close_input(&fmt);
            goto retry;
        }
    }else if(attempt){
        fast=fast_frames(fmt,idx,packet,hashes);
        if(!fast){
            avformat_close_input(&fmt);attempt=0;
            goto retry;
        }
    }
    if(!fast){dec=avcodec_alloc_context3(codec);if(!dec||avcodec_open2(dec,codec,NULL)<0)goto done;}
    unsigned v=avformat_version();
    printf("#format: frame checksums\n#version: 2\n#hash: SHA256\n#software: Lavf%u.%u.%u\n"
           "#tb 0: 1/25\n#media_type 0: video\n#codec_id 0: rawvideo\n#dimensions 0: %ux%u\n"
           "#sar 0: 0/1\n#stream#, dts,        pts, duration,     size, hash\n",
           v>>16,(v>>8)&255,v&255,cfg.first,cfg.second);
    if(fast){
        for(unsigned i=0;i<fast;i++)print_hash(i,hashes[i]);
        if(!fflush(stdout)&&!ferror(stdout))result=0;
        goto done;
    }
    unsigned count=0;
    for(;;){
        int rc=av_read_frame(fmt,packet);
        int end=rc==AV_END;
        if(!end){
            if(rc<0)goto done;
            struct PacketInfo info;memcpy(&info,packet,sizeof info);
            if(info.index!=idx){av_packet_unref(packet);continue;}
        }
        rc=avcodec_send_packet(dec,end?NULL:packet);av_packet_unref(packet);
        if(rc<0)goto done;
        for(;;){
            rc=avcodec_receive_frame(dec,frames[count&1]);
            if((!end&&rc==-EAGAIN)||(end&&rc==AV_END))break;
            if(rc<0||count==UINT32_MAX)goto done;
            if(++count%2==0){
                if(ordinary_pair(frames,count-2,gray))goto done;
                av_frame_unref(frames[0]);av_frame_unref(frames[1]);
            }
        }
        if(end)break;
    }
    if(count&&!(count%2)&&!fflush(stdout)&&!ferror(stdout))result=0;
done:
    discard_preview(&preview);
    av_frame_free(&frames[0]);av_frame_free(&frames[1]);av_packet_free(&packet);
    avcodec_free_context(&dec);avformat_close_input(&fmt);close(fd);
    if(result)fprintf(stderr,"invalid or incomplete gray8 PNG stream\n");
    return result;
}

// Explicit batch mode keeps FFmpeg loaded across independent jobs. Each
// output is a complete framehash document and ordinals restart per file.
int main(int argc,char **argv){
    if(argc==2)return process_video(argv[1],1);
    if(argc<3||strcmp(argv[1],"--batch"))return 2;
    for(int i=2;i<argc;++i){
        int rc=process_video(argv[i],i==2);
        if(rc)return rc;
    }
    return 0;
}
