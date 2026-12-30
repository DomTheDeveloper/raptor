#ifndef RAPTOR_LEDGER_ABI
#define RAPTOR_LEDGER_ABI
#include <stdint.h>
#include <stddef.h>
typedef struct { const uint32_t *a; const uint32_t *b; int64_t na; int64_t nb; } Row;
typedef struct { uint32_t *d; int64_t len; } Value;
void compute(const Row *rows, Value *out, size_t n);
#endif
