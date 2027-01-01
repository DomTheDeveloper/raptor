// Compare raw token encoding, independent of the LZ parser. Synthetic
// distances exercise code generation only. No decompression is attempted.
#include "../raptor/verified/io/queue_trees.c"
#include <assert.h>
#include <stdio.h>

enum { COUNT=16383, BYTES=65536 };
static unsigned char tape[COUNT*3],old_output[BYTES+1],new_output[BYTES];
static deflate_state ref,wide;
static unsigned blocks;

static void compare(unsigned n,unsigned carry){
    // A different capacity selects the original pinned writer. Separate
    // input storage also permits synthetic maximum-cost fixed codes.
    ref.pending_buf=old_output;
    ref.pending_buf_size=sizeof old_output;
    wide.pending_buf=new_output;
    wide.pending_buf_size=sizeof new_output;
    ref.lit_bufsize=wide.lit_bufsize=COUNT+1;
    ref.sym_buf=wide.sym_buf=tape;
    ref.sym_next=wide.sym_next=n*3;
    ref.pending=wide.pending=0;
    ref.bi_valid=wide.bi_valid=carry;
    ref.bi_buf=wide.bi_buf=0xaaaa&((1u<<carry)-1);
    compress_block(&ref,static_ltree,static_dtree);
    compress_block(&wide,static_ltree,static_dtree);
    bi_windup(&ref);
    bi_windup(&wide);
    assert(ref.pending==wide.pending);
    assert(!memcmp(old_output,new_output,wide.pending));
    blocks++;
}

static void token(unsigned i,unsigned d,unsigned v){
    tape[3*i]=d;
    tape[3*i+1]=d>>8;
    tape[3*i+2]=v;
}

int main(void){
    unsigned n=0;
    tr_static_init();
    for(unsigned d=0;d<=32768;d++){
        for(unsigned v=0;v<256;v++){
            token(n++,d,v);
            if(n==COUNT){
                compare(n,blocks%17);
                n=0;
            }
        }
    }
    compare(n,blocks%17);
    // Length 257, distance 32768 cost the maximum 31 fixed bits.
    for(unsigned i=0;i<COUNT;i++)token(i,32768,254);
    for(unsigned carry=0;carry<=16;carry++){
        compare(0,carry);
        compare(COUNT,carry);
    }
    printf("PASS %u fixed blocks covering 256 literals, all 8388608 length-distance combinations and 17 carry states\n",blocks);
}
