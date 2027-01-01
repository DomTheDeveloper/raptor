// Independent manual binding for the same interface and streaming schedule.
#include "../raptor/verified/io/contract.h"
#if APP==1
#define FOLD
const struct Schedule raptor_schedule={16,0,0,1,"SELECT [batch],[a],[b] FROM [tiles]"};
#elif APP==2
const struct Schedule raptor_schedule={3840,2160,261120,1,""};
#elif APP==3
const struct Schedule raptor_schedule={262144,1,65536,1,""};
#elif APP==5
const struct Schedule raptor_schedule={262144,1,65536,0,""};
#elif APP==4
#ifdef PRIOR_MEMBERS
const struct Schedule raptor_schedule={262144,1,262144,1,""};
#else
const struct Schedule raptor_schedule={262144,1,262144,0,""};
#endif
#else
#error unknown app
#endif
#include "tuned.c"
