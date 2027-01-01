#pragma once
// Linux x86-64 FFmpeg 7 ABI subset. Use opaque handles for allocations.
// Read the public struct prefixes via memcpy only after checking versions.
#include <stdint.h>
typedef struct AVFormatContext Format;
typedef struct AVCodecContext Decoder;
typedef struct AVCodec Codec;
typedef struct AVPacket Packet;
typedef struct AVFrame Frame;
struct FrameInfo {
    unsigned char *data[8];int linesize[8];unsigned char **ext;
    int width,height,nb_samples,format;
};
struct PacketInfo {void *buf;int64_t pts,dts;unsigned char*data;int size,index,flags;};
#define AV_END (-541478725)
#include <dlfcn.h>
// Keep the same ABI while deferring the loader until pure jobs can run.
// Resolve through one handle including its linked codec and utility libraries.
#define RAPTOR_AV_API(X) \
    X(unsigned,avformat_version,(void)) \
    X(unsigned,avcodec_version,(void)) \
    X(unsigned,avutil_version,(void)) \
    X(int,av_get_pix_fmt,(const char*)) \
    X(int,avformat_open_input,(Format**,const char*,const void*,void*)) \
    X(void,avformat_close_input,(Format**)) \
    X(int,av_find_best_stream,(Format*,int,int,int,const Codec**,int)) \
    X(int,av_read_frame,(Format*,Packet*)) \
    X(const Codec*,avcodec_find_decoder_by_name,(const char*)) \
    X(Decoder*,avcodec_alloc_context3,(const Codec*)) \
    X(void,avcodec_free_context,(Decoder**)) \
    X(int,avcodec_open2,(Decoder*,const Codec*,void*)) \
    X(int,avcodec_send_packet,(Decoder*,const Packet*)) \
    X(int,avcodec_receive_frame,(Decoder*,Frame*)) \
    X(Frame*,av_frame_alloc,(void)) \
    X(void,av_frame_free,(Frame**)) \
    X(void,av_frame_unref,(Frame*)) \
    X(int,av_frame_make_writable,(Frame*)) \
    X(Packet*,av_packet_alloc,(void)) \
    X(int,av_packet_make_writable,(Packet*)) \
    X(void,av_packet_free,(Packet**)) \
    X(void,av_packet_move_ref,(Packet*,Packet*)) \
    X(void,av_packet_unref,(Packet*)) \
    X(const void*,av_find_input_format,(const char*))
#define DECLARE(result,name,args) static result (*name) args;
RAPTOR_AV_API(DECLARE)
#undef DECLARE

static int load_video(void){
    static void *library;
    if(library)return 1;
    void *handle=dlopen("libavformat.so.61",RTLD_LOCAL|RTLD_LAZY);
    if(!handle)return 0;
#define RESOLVE(result,name,args) if(!(name=dlsym(handle,#name)))goto fail;
    RAPTOR_AV_API(RESOLVE)
#undef RESOLVE
    if(avformat_version()>>16!=61||avcodec_version()>>16!=61||avutil_version()>>16!=59)goto fail;
    library=handle;
    return 1;
fail:
    dlclose(handle);
    return 0;
}
#undef RAPTOR_AV_API
