#pragma once
#include <sys/mman.h>
#include <unistd.h>
// Advisory eviction only on SQLite's built-in read-only Unix file mapping.
// Acquire and release a fresh VFS reference within the current step. No
// mapping pointer survives across steps, re-preparation, or transaction end.
#ifndef SCAN_LIMIT
#define SCAN_LIMIT (4u*1024*1024)
#endif
#define MAP_CAP (128*1024*1024)
struct Window {
    sqlite3_file *file;
    int bytes;
    unsigned budget;
};
static void trim_scan(sqlite3 *db,struct Window *s,unsigned bytes){
    if(!s->budget)return;
    if(bytes<s->budget){s->budget-=bytes;return;}
    s->budget=0;
    if(!s->file){
        sqlite3_vfs *v=NULL;
        sqlite3_file *f=NULL;
        sqlite3_int64 n=0;
        if(sqlite3_db_readonly(db,"main")!=1||
           sqlite3_file_control(db,"main",SQLITE_FCNTL_VFS_POINTER,&v)!=SQLITE_OK||
           !v||v!=sqlite3_vfs_find("unix")||
           sqlite3_file_control(db,"main",SQLITE_FCNTL_FILE_POINTER,&f)!=SQLITE_OK||
           !f||!f->pMethods||f->pMethods->iVersion<3||
           !f->pMethods->xFetch||!f->pMethods->xUnfetch||
           f->pMethods->xFileSize(f,&n)!=SQLITE_OK||n<=SCAN_LIMIT)return;
        // Leave the final page to the pager (unixFetch requires EOF padding).
        long page=sysconf(_SC_PAGESIZE);
        if(page<=0||page>65536)return;
        if(n>MAP_CAP)n=MAP_CAP;
        s->bytes=(int)((n-page)/page*page);
        if(s->bytes<=0)return;
        s->file=f;
    }
    void *base=NULL;
    const sqlite3_io_methods *io=s->file->pMethods;
    if(io->xFetch(s->file,0,s->bytes,&base)!=SQLITE_OK||!base)return;
    int rc=madvise(base,s->bytes,MADV_DONTNEED);
    if(io->xUnfetch(s->file,0,base)==SQLITE_OK&&!rc)s->budget=SCAN_LIMIT;
}
