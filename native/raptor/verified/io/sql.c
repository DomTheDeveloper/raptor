#define _GNU_SOURCE
#include "contract.h"
#include "parallel.h"
#include "sqlite3.h"
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
#include "scan.h"
#define cfg raptor_schedule
struct Group {int64_t sum,rows;unsigned id;};
static int compare(const void *a,const void *b){
    const struct Group *x=a,*y=b;
    if(x->sum==y->sum)return (x->id>y->id)-(x->id<y->id);
    return (x->sum>y->sum)==(int)cfg.reverse?-1:1;
}
extern int raptor_row_view(sqlite3_stmt *,sqlite3_int64 *,U **,U **);
static int scan(sqlite3 *db,sqlite3_stmt *q,struct Group *groups){
    int rc;
    struct Window window={.budget=getenv("RAPTOR_SMALL")?0:SCAN_LIMIT};
    while((rc=sqlite3_step(q))==SQLITE_ROW){
        sqlite3_int64 key;
        U *a,*b;
        int n=(cfg.policy&RP_ROWVIEW)?raptor_row_view(q,&key,&a,&b):0;
        if(!n){
            if(sqlite3_column_type(q,0)!=SQLITE_INTEGER||
               sqlite3_column_type(q,1)!=SQLITE_BLOB||sqlite3_column_type(q,2)!=SQLITE_BLOB)return 0;
            key=sqlite3_column_int64(q,0);
            n=sqlite3_column_bytes(q,1);
            if(n!=sqlite3_column_bytes(q,2))return 0;
            a=(U*)sqlite3_column_blob(q,1);b=(U*)sqlite3_column_blob(q,2);
        }
        if(key<0||key>=cfg.first||n<=0||n>262144||!a||!b)return 0;
        // Fold has no writable arguments. Do not retain borrowed row pointers.
        long delta=raptor_fold(a,b,n);
        struct Group *g=&groups[key];
        if(delta<0||g->rows==INT64_MAX||g->sum>INT64_MAX-delta)return 0;
        g->sum+=delta;g->rows++;g->id=(unsigned)key;
        trim_scan(db,&window,2u*(unsigned)n);
    }
    if(rc!=SQLITE_DONE)return 0;
    return 1;
}
#include "partition.h"
int main(int argc,char**argv){
    if(argc!=2)return 2;
    sqlite3 *db=NULL;sqlite3_stmt *q=NULL;
    struct Group *groups=calloc(cfg.first,sizeof(*groups));
    int answer=3;
    if(!groups||sqlite3_open_v2(argv[1],&db,SQLITE_OPEN_READONLY|SQLITE_OPEN_NOMUTEX,NULL)!=SQLITE_OK)goto done;
    if(sqlite3_exec(db,"PRAGMA cache_size=-256;PRAGMA trusted_schema=OFF",NULL,NULL,NULL)!=SQLITE_OK)goto done;
    // Bound file-backed pages and leave SQLite in charge of locking and WAL.
    if(!getenv("RAPTOR_SMALL")&&sqlite3_exec(db,"PRAGMA mmap_size=134217728",NULL,NULL,NULL)!=SQLITE_OK)goto done;
    if(sqlite3_prepare_v2(db,cfg.query,-1,&q,NULL)!=SQLITE_OK)goto done;
    if(!partition(db,groups)&&!scan(db,q,groups))goto done;
    unsigned used=0;
    for(unsigned i=0;i<cfg.first;i++)if(groups[i].rows)groups[used++]=groups[i];
    qsort(groups,used,sizeof(*groups),compare);
    for(unsigned i=0;i<used;i++)
        if(printf("%u %" PRId64 " %" PRId64 "\n",groups[i].id,groups[i].rows,groups[i].sum)<0)goto done;
    if(!fflush(stdout)&&!ferror(stdout))answer=0;
done:
    if(answer)fprintf(stderr,"invalid group, row, query or output\n");
    sqlite3_finalize(q);sqlite3_close(db);free(groups);return answer;
}
