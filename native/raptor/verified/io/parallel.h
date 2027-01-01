#pragma once
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <semaphore.h>
#include <stdlib.h>
#include <string.h>

// Single producer. Each worker owns one slot until the completion signal.
// Threads live for one input. A failed launch runs that slot synchronously.
enum { MAX_JOBS=4 };
static unsigned parallelism(void){
    if(getenv("RAPTOR_SMALL"))return 1;
    const char *s=getenv("RAPTOR_THREADS");
    unsigned n=MAX_JOBS;
    if(s){
        if(s[0]<'1'||s[0]>'4'||s[1])return 1;
        n=(unsigned)(s[0]-'0');
    }
    cpu_set_t mask;
    if(sched_getaffinity(0,sizeof mask,&mask))return 1;
    unsigned permitted=CPU_COUNT(&mask);
    return permitted<n?(permitted?permitted:1):n;
}
struct Worker {
    pthread_t thread;
    sem_t start,finished;
    void (*run)(void *);
    void *arg;
    int active,busy;
};
static void acquire(sem_t *s){
    while(sem_wait(s))if(errno!=EINTR)abort();
}
static void release_slot(sem_t *s){
    if(sem_post(s))abort();
}
static void *worker_main(void *arg){
    struct Worker *w=arg;
    for(;;){
        acquire(&w->start);
        if(!w->run)return NULL;
        w->run(w->arg);
        release_slot(&w->finished);
    }
}
static void launch(struct Worker *w){
    if(sem_init(&w->start,0,0))return;
    if(!sem_init(&w->finished,0,0)){
        if(!pthread_create(&w->thread,NULL,worker_main,w)){w->active=1;return;}
        sem_destroy(&w->finished);
    }
    sem_destroy(&w->start);
}
static void submit(struct Worker *w,void (*run)(void *),void *arg){
    if(!w->active){run(arg);return;}
    if(w->busy)abort();
    w->arg=arg;w->run=run;w->busy=1;
    release_slot(&w->start);
}
static void finish(struct Worker *w){
    if(w->busy){acquire(&w->finished);w->busy=0;}
}
static void shutdown_worker(struct Worker *w){
    if(!w->active)return;
    finish(w);w->run=NULL;release_slot(&w->start);
    if(pthread_join(w->thread,NULL))abort();
    sem_destroy(&w->finished);sem_destroy(&w->start);
    w->active=0;
}
