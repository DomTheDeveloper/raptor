// Compile with the pinned amalgamation so the native Unix handle is
// inspected using its actual type. No offsets or path comparisons.
#include "../../../upstream/sqlite3.c"
const void *raptor_read_inode(sqlite3 *db){
    sqlite3_file *f=NULL;
    if(sqlite3_txn_state(db,"main")!=SQLITE_TXN_READ||
       sqlite3_file_control(db,"main",SQLITE_FCNTL_FILE_POINTER,&f)!=SQLITE_OK||
       !f||f->pMethods!=&posixIoMethods)return NULL;
    unixFile *u=(unixFile*)f;
    return u->eFileLock==SHARED_LOCK ? u->pInode : NULL;
}

// Called with a live read transaction on a private read-only connection.
// Inspect the schema that SQLite already loaded, avoiding a second SQL
// program over pragma_table_list and pragma_table_xinfo.
int raptor_partitionable(sqlite3 *db,const char *name){
    if(!raptor_read_inode(db))return 0;
    sqlite3_mutex_enter(db->mutex);
    sqlite3BtreeEnterAll(db);
    Btree *bt=db->aDb[0].pBt;
    Table *t=sqlite3FindTable(db,name,"main");
    int ok=bt&&t&&IsOrdinaryTable(t)&&HasRowid(t)&&!(t->tabFlags&TF_Shadow)&&
        sqlite3PagerGetJournalMode(sqlite3BtreePager(bt))==PAGER_JOURNALMODE_DELETE;
    if(ok)for(int i=0;i<t->nCol;i++){
        if(!sqlite3_stricmp(t->aCol[i].zCnName,"_rowid_")){ok=0;break;}
    }
    sqlite3BtreeLeaveAll(db);
    sqlite3_mutex_leave(db->mutex);
    return ok;
}

// Borrow a fully materialized result row until the next sqlite3_step.
// This statement belongs exclusively to one scanner. Type conversion,
// virtual zero tails and all other value representations use public APIs.
int raptor_row_view(sqlite3_stmt *q,sqlite3_int64 *key,unsigned char **a,unsigned char **b){
    Vdbe *v=(Vdbe*)q;
    Mem *m=v->pResultRow;
    if(!m||v->nResColumn!=3||(m[0].flags&MEM_TypeMask)!=MEM_Int||
       (m[1].flags&MEM_TypeMask)!=MEM_Blob||(m[2].flags&MEM_TypeMask)!=MEM_Blob||
       !m[1].z||!m[2].z||m[1].n<=0||m[1].n!=m[2].n)return 0;
    *key=m[0].u.i;
    *a=(unsigned char*)m[1].z;*b=(unsigned char*)m[2].z;
    return m[1].n;
}
