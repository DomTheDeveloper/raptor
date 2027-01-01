// Test worker-launch fallback deterministically, even on unconstrained hosts.
#include <errno.h>
#include <pthread.h>
int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr,
                          void *(*entry)(void *), void *arg){
    (void)thread;
    (void)attr;
    (void)entry;
    (void)arg;
    return EAGAIN;
}
