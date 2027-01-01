#pragma once
#undef BITBUF_NBITS
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wsign-compare"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#include "../../../upstream/deflate/lib/lib_common.h"
#define libdeflate_decompressor rp_decoder
#include "../../../upstream/deflate/lib/decoder.h"
#undef libdeflate_decompressor
#pragma GCC diagnostic pop
