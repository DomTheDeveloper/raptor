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
unsigned avformat_version(void);
unsigned avcodec_version(void);
unsigned avutil_version(void);
int av_get_pix_fmt(const char*);
int avformat_open_input(Format**,const char*,const void*,void*);
void avformat_close_input(Format**);
int av_find_best_stream(Format*,int,int,int,const Codec**,int);
int av_read_frame(Format*,Packet*);
const Codec* avcodec_find_decoder_by_name(const char*);
Decoder* avcodec_alloc_context3(const Codec*);
void avcodec_free_context(Decoder**);
int avcodec_open2(Decoder*,const Codec*,void*);
int avcodec_send_packet(Decoder*,const Packet*);
int avcodec_receive_frame(Decoder*,Frame*);
Frame* av_frame_alloc(void);
void av_frame_free(Frame**);
void av_frame_unref(Frame*);
int av_frame_make_writable(Frame*);
Packet* av_packet_alloc(void);
int av_packet_make_writable(Packet*);
void av_packet_free(Packet**);
void av_packet_move_ref(Packet*,Packet*);
void av_packet_unref(Packet*);
#define AV_END (-541478725)
