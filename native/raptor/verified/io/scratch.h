#pragma once
#include <sys/mman.h>
// A large decoded buffer is touched in full. Request transparent huge pages
// for its aligned interior only. Unsupported kernels keep ordinary pages.
static U *scratch_alloc(size_t raw){
    const size_t page=2u<<20;
    void *p=NULL;
    if(raw<page||posix_memalign(&p,page,raw))return malloc(raw);
    madvise(p,raw/page*page,MADV_HUGEPAGE);
    return p;
}
