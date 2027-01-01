#define _GNU_SOURCE
#include <sys/wait.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <linux/perf_event.h>
#include <sys/types.h>
#include <stdio.h>
#include <spawn.h>
#include <time.h>
#include <unistd.h>
#include <errno.h>
#include <string.h>
extern char **environ;
static long long now(void){
 struct timespec ts;
 clock_gettime(CLOCK_MONOTONIC,&ts);
 return ts.tv_sec*1000000000LL+ts.tv_nsec;
}
int main(int argc,char **argv){
 if(argc==1){
   struct perf_event_attr a={.type=PERF_TYPE_HARDWARE,.size=sizeof(a),.config=PERF_COUNT_HW_CPU_CYCLES,.exclude_kernel=1,.exclude_hv=1};
   int fd=syscall(SYS_perf_event_open,&a,0,-1,-1,0);
   if(fd<0) {printf("perf_event_open: %s\n",strerror(errno));return 0;}
   close(fd);puts("cycles available");return 0;
 }
 if(argc<3) return 126;
 pid_t pid;
 long long start=now();
 int err=posix_spawnp(&pid,argv[2],NULL,NULL,&argv[2],environ);
 if(err) {fprintf(stderr,"spawn: %s\n",strerror(err));return 126;}
 struct rusage ru;
 int status;
 if(wait4(pid,&status,0,&ru)<0)return 126;
 long long stop=now();
 FILE *out=fopen(argv[1],"w");
 if(!out)return 126;
 fprintf(out,"%lld %ld %lld %lld\n",stop-start,ru.ru_maxrss,1000000LL*ru.ru_utime.tv_sec+ru.ru_utime.tv_usec,1000000LL*ru.ru_stime.tv_sec+ru.ru_stime.tv_usec);
 fclose(out);
 return WIFEXITED(status)?WEXITSTATUS(status):128+WTERMSIG(status);
}
