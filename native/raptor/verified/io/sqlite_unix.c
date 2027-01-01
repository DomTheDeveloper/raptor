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
