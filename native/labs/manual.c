// Independent manual binding for the same interface and streaming schedule.
#include "../raptor/verified/io/contract.h"
// Match the new runtime policies in the current control. Set ORIGINAL
// to bind the prior runtime with the original zero-padded schedule.
#ifdef ORIGINAL
#define ENABLE(x) 0
#else
#define ENABLE(x) (x)
#endif
#if defined(PRE_JOIN) || defined(ORIGINAL)
#define JOIN_POLICY 0
#define RELEASE_POLICY 0
#else
#define JOIN_POLICY RP_JOIN
#define RELEASE_POLICY RP_RELEASE
#endif
#if defined(FROZEN) || defined(PRE_JOIN) || defined(ORIGINAL)
#define STAGE(x) 0
#else
#define STAGE(x) (x)
#endif
#if defined(PRIOR_STAGE) || defined(FROZEN) || defined(PRE_JOIN) || defined(ORIGINAL)
#define ADVANCE(x) 0
#else
#define ADVANCE(x) (x)
#endif
#if APP==1
#define FOLD
#if !defined(FROZEN) && !defined(ORIGINAL) && !defined(PRE_JOIN)
#define UNORDERED_SUM
#endif
const struct Schedule raptor_schedule={16,0,0,1,"SELECT [batch],[a],[b] FROM [tiles]",ENABLE(RP_PARTITION)|ADVANCE(RP_ROWVIEW)};
#elif APP==2
const struct Schedule raptor_schedule={3840,2160,261120,1,"",ENABLE(RP_REUSE)|STAGE(RP_PLANES)|ADVANCE(RP_AHEAD)};
#elif APP==3
#if defined(PRIOR_OVERLAP) || defined(PRIOR_STAGE) || defined(FROZEN) || defined(PRE_JOIN) || defined(ORIGINAL)
const struct Schedule raptor_schedule={262144,1,65536,1,"",STAGE(RP_TOKENS)};
#else
#define WIRE_ORDER
#ifdef PRIOR_TOKENS
const struct Schedule raptor_schedule={262144,1,65536,0,"",RP_TOKENS};
#else
const struct Schedule raptor_schedule={262144,1,65536,0,"",RP_TOKENS|RP_SYMMETRIC};
#endif
#endif
#elif APP==5
const struct Schedule raptor_schedule={262144,1,65536,0,"",ENABLE(RP_BATCH)|JOIN_POLICY|STAGE(RP_RELEASE)};
#elif APP==4
#ifdef PRIOR_MEMBERS
const struct Schedule raptor_schedule={262144,1,262144,1,""};
#else
const struct Schedule raptor_schedule={262144,1,262144,0,"",ENABLE(RP_BATCH)|RELEASE_POLICY};
#endif
#else
#error unknown app
#endif
#include "tuned.c"
