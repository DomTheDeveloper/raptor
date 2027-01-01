#pragma once
// Level-one block writer adapted from libdeflate v1.23. See
// upstream/deflate/COPYING and the copyright in lib/level1.h.
// Keep its private struct distinct from the shared library's opaque type.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wsign-compare"
#pragma GCC diagnostic ignored "-Wunused-function"
#include "../../../upstream/deflate/lib/deflate_compress.h"
#define libdeflate_compressor rp_coder
#include "../../../upstream/deflate/lib/level1.h"
#undef libdeflate_compressor
#pragma GCC diagnostic pop
#include <stdlib.h>


// A match already accounts for every skipped byte. Only index its last
// two interior positions for the next search. Updating the base must still
// account for the entire distance, including a possible window crossing.
static forceinline void index_tail(struct ht_matchfinder *mf,const u8 **base,
        const u8 *p,const u8 *end,u32 count,u32 *hash){
    if(unlikely(end-p<count+HT_MATCHFINDER_REQUIRED_NBYTES))return;
    int pos=p-*base;
    if(pos+(int)count-1>=32768){
        ht_matchfinder_slide_window(mf);
        *base+=32768;
        pos-=32768;
    }
    // All matches contain at least four bytes including the first.
    STATIC_ASSERT(HT_MATCHFINDER_MIN_MATCH_LEN>=4);
    STATIC_ASSERT(HT_MATCHFINDER_BUCKET_SIZE==2);
    for(u32 i=count-2;i<count;i++){
        u32 key=lz_hash(get_unaligned_le32(p+i),HT_MATCHFINDER_HASH_ORDER);
        mf_pos_t *tab=mf->hash_tab[key];
        tab[1]=tab[0];
        tab[0]=(mf_pos_t)(pos+(int)i);
    }
    *hash=lz_hash(get_unaligned_le32(p+count),HT_MATCHFINDER_HASH_ORDER);
}

static struct rp_coder *new_coder(void){
    struct rp_coder *c=aligned_alloc(_Alignof(struct rp_coder),sizeof(struct rp_coder));
    if(c){
        c->compression_level=1;
        c->nice_match_length=32;
        deflate_init_static_codes(c);
    }
    return c;
}

// All non-final jobs end with an empty stored block. We still own the
// output bit buffer, so we know exactly how many zero padding bits to add.
static size_t write_job(struct rp_coder *c,const u8 *in,size_t n,u8 *out,
                        size_t capacity,bool last){
    if(!c||!n||n>(16u<<20)||capacity<6)return 0;
    struct deflate_output_bitstream os={.next=out,.end=out+capacity-6};
    const u8 *end=in+n,*base=in;
    u32 hash=0;
    ht_matchfinder_init(&c->p.f.ht_mf);
    do {
        const u8 *start=in;
        const u8 *limit=choose_max_block_end(in,end,FAST_SOFT_MAX_BLOCK_LENGTH);
        struct deflate_sequence *seq=c->p.f.sequences;
        deflate_begin_sequences(c,seq);
        do {
            unsigned available=(unsigned)(end-in);
            if(available<HT_MATCHFINDER_REQUIRED_NBYTES){
                while(in<end)deflate_choose_literal(c,*in++,false,seq);
                break;
            }
            u32 max=MIN(available,DEFLATE_MAX_MATCH_LEN),offset;
            u32 len=ht_matchfinder_longest_match(&c->p.f.ht_mf,&base,in,
                                max,MIN(max,32u),&hash,&offset);
            if(len){
                deflate_choose_match(c,len,offset,false,&seq);
#ifdef RP_MEMBER_ENCODER
                // Independent members must reproduce the full level-one dictionary.
                ht_matchfinder_skip_bytes(&c->p.f.ht_mf,&base,in+1,end,len-1,&hash);
#else
                index_tail(&c->p.f.ht_mf,&base,in+1,end,len-1,&hash);
#endif
                in+=len;
            }else deflate_choose_literal(c,*in++,false,seq);
        }while(in<limit&&seq<c->p.f.sequences+FAST_SEQ_STORE_LENGTH);
        deflate_finish_block(c,&os,start,in-start,c->p.f.sequences,last&&in==end);
        if(os.overflow)return 0;
    }while(in<end);
    if(os.bitcount>7)return 0;
    // Flush remaining payload bits. BFINAL=0 and BTYPE=00 for the
    // non-final empty block. Its header may straddle a byte boundary.
    if(os.bitcount||!last)*os.next++=(u8)(os.bitbuf&((1u<<os.bitcount)-1));
    if(!last){
        if(os.bitcount>5)*os.next++=0;
        *os.next++=0;*os.next++=0;*os.next++=255;*os.next++=255;
    }
    return os.next-out;
}
