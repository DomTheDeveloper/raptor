#pragma once
// libdeflate.so.0 public C ABI. Only use exact-size decodes.
#include <stdlib.h>
#ifndef LIBDEFLATE_H
struct libdeflate_decompressor;
extern struct libdeflate_decompressor *libdeflate_alloc_decompressor(void);
extern void libdeflate_free_decompressor(struct libdeflate_decompressor *);
extern int libdeflate_gzip_decompress_ex(struct libdeflate_decompressor *,const void*,size_t,void*,size_t,size_t*,size_t*);
extern int libdeflate_zlib_decompress_ex(struct libdeflate_decompressor *,const void*,size_t,void*,size_t,size_t*,size_t*);
extern uint32_t libdeflate_crc32(uint32_t,const void*,size_t);
#endif
static inline uint32_t be32(const U *s){
    return ((uint32_t)s[0]<<24)|((uint32_t)s[1]<<16)|((uint32_t)s[2]<<8)|s[3];
}
