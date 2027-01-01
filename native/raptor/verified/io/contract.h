#pragma once
#include <stdint.h>
// Only compiler-checked constants cross the interface. The ELF symbol is
// read-only. SQL is generated solely from restricted identifiers.
enum { RP_PARTITION=1, RP_REUSE=2, RP_BATCH=4, RP_JOIN=8, RP_RELEASE=16, RP_TOKENS=32, RP_PLANES=64, RP_AHEAD=128, RP_ROWVIEW=256, RP_SYMMETRIC=512 };
struct Schedule {
    uint32_t first, second, tile, reverse;
    char query[316];
    uint32_t policy;
};
#ifdef __cplusplus
static_assert(sizeof(Schedule)==336);
#else
extern const struct Schedule raptor_schedule;
typedef unsigned char U;
long raptor_fold(U*,U*,long);
long raptor_inplace(U*,U*,long);
#endif
