// Test worker-launch fallback deterministically, even on unconstrained hosts.
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
extern int __real_pthread_create(pthread_t *,const pthread_attr_t *,
                                 void *(*)(void *),void *);
int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr,
                          void *(*entry)(void *), void *arg){
    static atomic_uint calls;
    const char *fail=getenv("RAPTOR_TEST_FAIL_AT");
    if(!fail||atomic_fetch_add(&calls,1)+1==strtoul(fail,NULL,10))return EAGAIN;
    return __real_pthread_create(thread,attr,entry,arg);
}
