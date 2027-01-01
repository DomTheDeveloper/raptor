# Private level-one encoder

The files in this directory come from [zlib 1.3.1](https://github.com/madler/zlib/tree/51b7f2abdade71cd9bb0e7a373ef2610ec6f9daf) under its [license](LICENSE). This is an altered source distribution for the native RAPTOR backend.

The modified sources are deflate.c and trees.c. In the fast parser at level one it calls [strict_match.h](../../raptor/verified/io/strict_match.h) to compare eight bytes at a time on the little-endian native target. The four-probe limit, order of candidates, early stopping threshold and distance cutoff follow the level-one configuration. The checked pipeline does not expose custom tuning of that configuration. Other levels use the standard adapter.

The build compiles the selected encoder files with private visibility and section garbage collection, using the system zlib development headers. It continues to link system zlib for input and checksums. The byte-replay tests compare the compressed output with the reference implementation on the tested host.

When the native queue builds trees.c through [queue_trees.c](../../raptor/verified/io/queue_trees.c), the private symbol buffer can use [pack_bits.h](../../raptor/verified/io/pack_bits.h) for fixed and dynamic block output. The standard overlaid symbol buffer and builds without RAPTOR_PACK_HEADER retain the original writer. Tree construction, code length selection, stored blocks and final padding remain in the pinned library.
