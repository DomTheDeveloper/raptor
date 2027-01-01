// Diagnostic builds only. Use thread CPU time for each call because
// workers overlap. The process clock also includes uninstrumented work.
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <stdatomic.h>
static _Atomic unsigned long long rp_ns[9];
static unsigned long long rp_clock(clockid_t id){
    struct timespec ts;
    if(clock_gettime(id,&ts))abort();
    return 1000000000ULL*ts.tv_sec+ts.tv_nsec;
}
#define RP_TIME(index,expression) ({                                      \
    unsigned long long rp_start=rp_clock(CLOCK_THREAD_CPUTIME_ID);         \
    __auto_type rp_result=(expression);                                   \
    unsigned long long rp_stop=rp_clock(CLOCK_THREAD_CPUTIME_ID);          \
    atomic_fetch_add_explicit(rp_ns+index,rp_stop-rp_start,memory_order_relaxed); \
    rp_result;                                                             \
})
__attribute__((destructor)) static void rp_times(void){
    fprintf(stderr,"RAPTOR_CPU_NS %llu",rp_clock(CLOCK_PROCESS_CPUTIME_ID));
    for(unsigned i=0;i<9;i++)fprintf(stderr," %llu",atomic_load(rp_ns+i));
    fputc('\n',stderr);
}
