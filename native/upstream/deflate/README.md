# Pinned libdeflate implementation details

The native x86-64 pipeline uses selected files from [libdeflate v1.23](https://github.com/ebiggers/libdeflate/tree/78051988f96dc8d8916310d8b24021f01bd9e102). See [COPYING](COPYING). The build still uses the system library for its public compressor, checksum and decompressor interfaces.

The following files have local adaptations.

- lib/level1.h keeps lines 1–2388 of lib/deflate_compress.c with near-optimal parsing disabled. It contains the sequence store, match finder support and block writer used by the direct Fast gzip path.
- lib/decoder.h keeps lines 1–1082 of lib/deflate_decompress.c, through the default decoder template instantiation. The runtime uses its own zero-initialized decoder instance.
- lib/decompress_template.h adds a callback and context to the private function. After a block it passes the current output offset to the producer. The output pointer has no restrict qualifier because completed pairs can be consumed concurrently. The distance, input length and output length checks remain enabled.

All other upstream files in this directory are unchanged. The private encoder and decoder use separate type names. Do not pass a private instance to a dynamically linked function. The implementation under [io](../../raptor/verified/io/) controls buffer ownership, history updates, framing and error recovery. This is an x86-64 subset and does not build the complete library.
