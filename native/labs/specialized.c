// The hand-written control sees the same constants and complete driver.
#define _GNU_SOURCE
#define pair manual_pair
#include "manual.c"
#undef pair
#if APP==1
#include "../raptor/verified/io/sql.c"
#elif APP==2
#include "../raptor/verified/io/av.c"
#elif APP==3
#include "../raptor/verified/io/strict.c"
#elif APP==4
#include "../raptor/verified/io/members.c"
#elif APP==5
#include "../raptor/verified/io/fastgz.c"
#endif
