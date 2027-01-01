// Exercise the private queue without going through a particular byte map.
// This test must fail if the queue was not actually entered.
#define main pipeline_main
#include "../raptor/verified/io/strict.c"
#undef main

const struct Schedule raptor_schedule={65536,1,65536,0,"",RP_TOKENS};
long raptor_inplace(U *a,U *b,long n){
    (void)a;(void)b;(void)n;
    abort();
}

int main(int argc,char **argv){
    if(argc!=2)return 2;
    unsigned stride=(unsigned)strtoul(argv[1],NULL,10);
    static U input[524288];
    if(!stride||stride>sizeof input)return 2;
    z_stream z={0};
    if(deflateInit2(&z,1,Z_DEFLATED,-15,8,Z_DEFAULT_STRATEGY)!=Z_OK)return 3;
    start_tokens(&z);
    if(!z.opaque)return 4;
    size_t n;
    while((n=fread(input,1,stride,stdin)))tokenize(&z,input,(unsigned)n);
    if(ferror(stdin))return 5;
    tokenize(&z,NULL,0);
    int failed=end_tokens(&z);
    return failed||deflateEnd(&z)!=Z_OK||fflush(stdout)||ferror(stdout);
}
