#pragma once
#include <cstdint>
#include <cstddef>
// x86-64 SysV. Caller owns disjoint buffers and a consistent table and totals.
// q=INT32_MIN denotes an empty slot, otherwise |q|<=81920, |p|<=54000000.
// cap<=1048576. Requires exclusive access during the call.
struct Row{int32_t q,p;};
struct Stats{int64_t n,u,t;};
struct Op{uint32_t id,kind;int32_t q,p;}; // 0 replace 1 insert 2 delete
static_assert(sizeof(Row)==8 && sizeof(Stats)==24 && sizeof(Op)==16);
// Success 0 writes [0,15*n,t,t,t,t-7*u,u]. Errors leave state and output intact.
// 1 bad id/cap, 2 bad kind, 3 value outside specialization (except deletion),
// 4 occupied on insert, or vacant on replace/delete. Deletion clears {INT32_MIN,0}.
// Batch outputs reuse one buffer. Stops on first error with earlier edits committed.
extern "C" {
int nano_one(Row*,size_t,Stats*,const Op*,int64_t*);
int nano_many(Row*,size_t,Stats*,const Op*,size_t,int64_t*,size_t);
int rust_one(Row*,size_t,Stats*,const Op*,int64_t*);
int rust_many(Row*,size_t,Stats*,const Op*,size_t,int64_t*,size_t);
}
