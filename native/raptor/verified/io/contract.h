#pragma once
#include <stdint.h>
// Only compiler-checked constants cross the interface. The ELF symbol is
// read-only. SQL is generated solely from restricted identifiers.
struct Schedule {
    uint32_t first, second, tile, reverse;
    char query[320];
};
#ifdef __cplusplus
static_assert(sizeof(Schedule)==336);
#else
extern const struct Schedule raptor_schedule;
typedef unsigned char U;
long raptor_fold(U*,U*,long);
long raptor_inplace(U*,U*,long);
#endif
