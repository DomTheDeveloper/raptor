#pragma once
// Specialization of the pinned zlib level-one parser (see upstream/zlib).
// Only for raw deflate, 32 KiB history, memLevel 8, no intermediate flush.
// Three five-bit shifts erase the entire 15-bit rolling key. Rebuilding
// from those bytes breaks the dependency on the previous match length.
static inline unsigned insert3(deflate_state *s,unsigned pos){
    const Bytef *w=s->window+pos;
    unsigned key=((w[0]<<10)^(w[1]<<5)^w[2])&32767u;
    unsigned prev=s->head[key];
    s->prev[pos&32767u]=prev;
    s->head[key]=(Pos)pos;
    return prev;
}
static void finish_block(deflate_state *s,int last){
    char *raw=s->block_start<0?NULL:(char*)s->window+s->block_start;
    rp_post_block(s,raw,(long)s->strstart-s->block_start,last);
    s->block_start=s->strstart;
}
static int tokenize(z_stream *z,U *input,unsigned bytes){
    deflate_state *s=z->state;
    struct Tokens *q=z->opaque;
    z->next_in=input;z->avail_in=bytes;
    for(;;){
        if(s->lookahead<MIN_LOOKAHEAD){
            fill_window(s);
            if(s->lookahead<MIN_LOOKAHEAD&&bytes)return 0;
            if(!s->lookahead){finish_block(s,1);return 0;}
        }
        unsigned pos=s->strstart,end=pos+s->lookahead,used=s->sym_next;
        U *symbols=q->blocks[q->next].symbols;
        do{
            unsigned left=end-pos,match=0,distance=0;
            unsigned head=left>=3?insert3(s,pos):0;
            if(head&&pos-head<=32768-MIN_LOOKAHEAD){
                s->strstart=pos;s->lookahead=left;
                match=rp_match(s,head);
                if(match>=3)distance=pos-s->match_start;
            }
            unsigned code;
            if(distance){
                code=match-3;
                if(match<=4&&left-match>=3){
                    insert3(s,pos+1);
                    insert3(s,pos+2);
                    if(match==4)insert3(s,pos+3);
                }
                pos+=match;
            }else code=s->window[pos++];
            // One little-endian store. The next symbol overwrites the spare
            // byte. sym_end leaves three bytes of slack in every slot.
            uint32_t token=distance|(code<<16);
            memcpy(symbols+used,&token,sizeof token);
            used+=3;
        }while(end-pos>=MIN_LOOKAHEAD&&used<s->sym_end);
        s->sym_next=used;s->strstart=pos;s->lookahead=end-pos;
        if(used==s->sym_end)finish_block(s,0);
    }
}
