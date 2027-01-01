#pragma once
extern const void *raptor_read_inode(sqlite3 *db);
struct Part {
    struct Worker worker;
    sqlite3 *db;
    const void *inode;
    const char *path;
    sqlite3_int64 lo,hi;
    struct Group *groups;
    int ok;
};
static void read_part(void *arg){
    struct Part *p=arg;
    sqlite3_stmt *q=NULL;
    char sql[416];
    snprintf(sql,sizeof sql,"%s WHERE _rowid_ BETWEEN ?1 AND ?2",cfg.query);
    sqlite3 *db=p->db;
    if(!db){
        if(sqlite3_open_v2(p->path,&db,SQLITE_OPEN_READONLY|SQLITE_OPEN_NOMUTEX,NULL)||
           sqlite3_exec(db,"PRAGMA trusted_schema=OFF;PRAGMA cache_size=-256;"
              "PRAGMA mmap_size=134217728;BEGIN;SELECT 1 FROM sqlite_schema LIMIT 1",
              NULL,NULL,NULL)||raptor_read_inode(db)!=p->inode)goto done;
    }
    if(!sqlite3_prepare_v2(db,sql,-1,&q,NULL)&&
       !sqlite3_bind_int64(q,1,p->lo)&&!sqlite3_bind_int64(q,2,p->hi))
        p->ok=scan(db,q,p->groups);
done:
    sqlite3_finalize(q);
    if(!p->db)sqlite3_close(db);
}
// A read transaction on a rollback-journal database keeps the shared
// lock through all joins. Require the same open Unix inode for each reader.
// WAL snapshots, views, virtual tables and shadowed rowids stay serial.
static int partition(sqlite3 *db,struct Group *groups){
    if(!(cfg.policy&RP_PARTITION)||getenv("RAPTOR_SMALL"))return 0;
    unsigned lanes=parallelism();
    if(lanes<2)return 0;
    sqlite3_file *f=NULL;
    sqlite3_int64 bytes=0;
    if(sqlite3_file_control(db,"main",SQLITE_FCNTL_FILE_POINTER,&f)||!f||
       !f->pMethods||f->pMethods->xFileSize(f,&bytes)||bytes<(16<<20))return 0;
    const char *table=strrchr(cfg.query,'[');
    if(!table||strlen(table)>50||strlen(table)<3)return 0;
    char name[51],sql[512];
    memcpy(name,table+1,strlen(table)-2);
    name[strlen(table)-2]=0;
    // The table token is a bracket-quoted compiler-checked identifier.
    snprintf(sql,sizeof sql,
        "SELECT (SELECT _rowid_ FROM %s ORDER BY _rowid_ LIMIT 1),"
        "(SELECT _rowid_ FROM %s ORDER BY _rowid_ DESC LIMIT 1) "
        "FROM pragma_table_list WHERE schema='main' AND name=?1 COLLATE NOCASE "
        "AND type='table' AND wr=0 AND NOT EXISTS "
        "(SELECT 1 FROM pragma_table_xinfo(?1) WHERE name='_rowid_' COLLATE NOCASE)",table,table);
    sqlite3_stmt *q=NULL;
    if(sqlite3_exec(db,"BEGIN;SELECT 1 FROM sqlite_schema LIMIT 1",NULL,NULL,NULL))return 0;
    const void *inode=raptor_read_inode(db);
    const char *path=sqlite3_db_filename(db,"main");
    if(!inode||!path||sqlite3_prepare_v2(db,"PRAGMA main.journal_mode",-1,&q,NULL)||
       sqlite3_step(q)!=SQLITE_ROW||!sqlite3_column_text(q,0)||
       strcmp((const char*)sqlite3_column_text(q,0),"delete"))goto skip;
    sqlite3_finalize(q);q=NULL;
    if(sqlite3_prepare_v2(db,sql,-1,&q,NULL)||sqlite3_bind_text(q,1,name,-1,SQLITE_STATIC)||
       sqlite3_step(q)!=SQLITE_ROW||sqlite3_column_type(q,0)!=SQLITE_INTEGER||
       sqlite3_column_type(q,1)!=SQLITE_INTEGER)goto skip;
    sqlite3_int64 lo=sqlite3_column_int64(q,0),hi=sqlite3_column_int64(q,1);
    sqlite3_finalize(q);q=NULL;
    __int128 count=(__int128)hi-lo+1;
    if(count<256)return 0;
    struct Part parts[MAX_JOBS]={0};
    struct Group *tmp=calloc((size_t)lanes*cfg.first,sizeof(*tmp));
    if(!tmp)return 0;
    for(unsigned i=0;i<lanes;i++){
        struct Part *p=parts+i;
        p->lo=lo+count*i/lanes;p->hi=lo+count*(i+1)/lanes-1;
        p->groups=tmp+i*cfg.first;p->inode=inode;p->path=path;
        if(i+1==lanes)p->db=db;
        else launch(&p->worker);
        submit(&p->worker,read_part,p);
    }
    int ok=1;
    for(unsigned i=0;i<lanes;i++){
        struct Part *p=parts+i;
        shutdown_worker(&p->worker);
        if(!p->ok)ok=0;
        for(unsigned k=0;i&&ok&&k<cfg.first;k++){
            struct Group *g=tmp+k,*v=p->groups+k;
            if(g->rows>INT64_MAX-v->rows||g->sum>INT64_MAX-v->sum){ok=0;break;}
            g->id=k;g->rows+=v->rows;g->sum+=v->sum;
        }
    }
    if(ok)memcpy(groups,tmp,cfg.first*sizeof(*groups));
    free(tmp);
    return ok;
skip:
    sqlite3_finalize(q);
    return 0;
}
