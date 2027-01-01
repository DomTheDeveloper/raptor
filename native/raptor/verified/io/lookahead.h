#pragma once
// This work is speculative. Only the normal FFmpeg demuxer can certify
// packet boundaries, selected stream, ordering, flags and end of input.
enum { MAX_AHEAD=32 };
struct Preview;
struct PreviewLane {
    struct Worker worker;
    struct Preview *preview;
    unsigned id;
    int ok;
};
struct Preview {
    U *bytes;
    U (*hashes)[32];
    struct PacketInfo packet[MAX_AHEAD];
    unsigned count,lanes;
    unsigned source[MAX_AHEAD];
    struct PreviewLane lane[MAX_JOBS-1];
};

// Locate disjoint, complete PNG candidates. The ordinary grayscale decoder
// checks each chunk CRC, header, exact output length and allowed filters.
static int locate(struct Preview *p,size_t bytes){
    U *begin=p->bytes,*end=begin+bytes;
    const char signature[]="\211PNG\r\n\032\n";
    while(begin<end){
        U *start=memmem(begin,(size_t)(end-begin),signature,8);
        if(!start)break;
        if(p->count==MAX_AHEAD)return 0;
        U *q=start+8;
        for(;;){
            if(end-q<12)return 0;
            uint32_t n=be32(q);
            if(n>(size_t)(end-q)-12)return 0;
            int last=!memcmp(q+4,"IEND",4);
            q+=12+n;
            if(last)break;
        }
        p->packet[p->count++]=(struct PacketInfo){.data=start,.size=(int)(q-start),.flags=1};
        begin=q;
    }
    return p->count&&!(p->count&1);
}
static int equal_packet(struct PacketInfo a,struct PacketInfo b){
    return a.size==b.size&&a.flags==b.flags&&b.data&&!memcmp(a.data,b.data,a.size);
}
static void preview_lane(void *arg){
    struct PreviewLane *l=arg;
    struct Preview *p=l->preview;
    size_t raw=(size_t)(cfg.first+1)*cfg.second;
    struct Scratch s={.dec=libdeflate_alloc_decompressor()};
    if(!s.dec)return;
    struct FrameInfo v[2]={0};
    U *packed=NULL;
    size_t capacity=0;
    for(int k=0;k<2;k++){
        s.rows[k]=scratch_alloc(raw);
        if(!s.rows[k])goto done;
        v[k].data[0]=s.rows[k]+1;
        v[k].linesize[0]=cfg.first+1;
    }
    unsigned ordinal=0;
    for(unsigned i=0;i<p->count;i+=2){
        if(p->source[i]!=i||ordinal++%p->lanes!=l->id)continue;
        for(int k=0;k<2;k++){
            struct PacketInfo packet=p->packet[i+k];
            // Keep the original chunks immutable for the demux check.
            // Concatenate only validated IDAT payloads into reusable space.
            if(capacity<(size_t)packet.size){
                U *buf=realloc(packed,packet.size);
                if(!buf)goto done;
                packed=buf;capacity=packet.size;
            }
            int ok=unpack_plane(&s,packet,k,packed);
            if(!ok)goto done;
        }
        if(pair(v,p->hashes+i))goto done;
    }
    l->ok=1;
done:
    free(packed);free(s.rows[0]);free(s.rows[1]);
    libdeflate_free_decompressor(s.dec);
}
static void discard_preview(struct Preview *p){
    for(unsigned i=0;i<p->lanes;i++)shutdown_worker(&p->lane[i].worker);
    free(p->bytes);
    p->bytes=NULL;p->lanes=0;
}
static void start_preview(struct Preview *p,int fd,off_t size,U hashes[][32]){
    unsigned available=parallelism();
    size_t raw=(size_t)(cfg.first+1)*cfg.second;
    if(!(cfg.policy&RP_AHEAD)||available<2||size<90||size>(8<<20)||
       raw>(1u<<24)||raw<(1u<<20))return;
    p->bytes=malloc(size);
    if(!p->bytes||pread(fd,p->bytes,size,0)!=size||!locate(p,size))goto fail;
    // The graph is pure and both outputs feed only their own frame hashes.
    // Collapse identical ordered pairs within this invocation.
    unsigned unique=0;
    for(unsigned i=0;i<p->count;i+=2){
        unsigned j=0;
        for(;j<i;j+=2){
            if(equal_packet(p->packet[i],p->packet[j])&&
               equal_packet(p->packet[i+1],p->packet[j+1]))break;
        }
        p->source[i]=j;
        unique+=i==j;
    }
    if(2*raw*unique>(384u<<20))goto fail;
    p->hashes=hashes;
    p->lanes=available-1;
    if(p->lanes>unique)p->lanes=unique;
    while(p->lanes>1&&2*raw*p->lanes>(48u<<20))p->lanes--;
    for(unsigned i=0;i<p->lanes;i++){
        struct PreviewLane *l=p->lane+i;
        l->id=i;l->preview=p;
        launch(&l->worker);
        if(!l->worker.active)goto fail;
        submit(&l->worker,preview_lane,l);
    }
    return;
fail:
    discard_preview(p);
}
static int verify_preview(struct Preview *p,Format *fmt,int idx,Packet *packet){
    unsigned n=0;
    int rc;
    while((rc=av_read_frame(fmt,packet))>=0){
        struct PacketInfo info;
        memcpy(&info,packet,sizeof info);
        int ok=1;
        if(info.index==idx)ok=n<p->count&&equal_packet(p->packet[n++],info);
        av_packet_unref(packet);
        if(!ok)return 0;
    }
    if(rc!=AV_END||n!=p->count)return 0;
    for(unsigned i=0;i<p->lanes;i++){
        finish(&p->lane[i].worker);
        if(!p->lane[i].ok)return 0;
    }
    for(unsigned i=0;i<n;i+=2)
        if(i!=p->source[i])memcpy(p->hashes+i,p->hashes+p->source[i],64);
    return 1;
}
