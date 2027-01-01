// Exercise the speculative path directly, before the streaming fallback.
#define main pipeline_main
#include "specialized.c"
#undef main
#include <assert.h>

int main(void){
    FILE *src=fopen("work/input.gz","rb");
    struct Early e={0};
    assert(src&&open_early(src,&e));
    FILE *sink=tmpfile();
    assert(sink&&dup2(fileno(sink),fileno(stdout))>=0);
    fclose(sink);
    e.src[e.trailer-e.src]^=1;
    for(unsigned lanes=2;lanes<=4;lanes++){
        assert(split_stream(e.data,e.n,lanes,&e)==0);
        assert(ftell(stdout)==0);
    }
    free(e.src);free(e.data);fclose(src);

    struct Queue q={.count=3};
    for(unsigned i=0;i<3;i++){
        struct Segment *j=&q.jobs[i];
        j->out=malloc(1);
        assert(j->out);
        *j->out='A'+i;
        j->used=1;
    }
    atomic_store(&q.jobs[2].complete,1);
    write_prefix(&q);
    assert(q.published==0&&ftell(stdout)==0);
    atomic_store(&q.jobs[0].complete,1);
    write_prefix(&q);
    assert(q.published==1&&!q.jobs[0].out&&ftell(stdout)==11);
    atomic_store(&q.jobs[1].complete,1);
    write_prefix(&q);
    write_prefix(&q);
    assert(q.published==3&&!q.failed&&ftell(stdout)==13);
    assert(!fflush(stdout));
    U data[3];
    assert(pread(fileno(stdout),data,3,10)==3);
    assert(!memcmp(data,"ABC",3));
    return 0;
}
