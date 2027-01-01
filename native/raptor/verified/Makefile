CXX ?= g++
CC = gcc
CXXFLAGS ?= -std=c++17 -Oz --param=ggc-min-expand=10 --param=ggc-min-heapsize=16384 -DNDEBUG -Wall -Wextra -pipe
CC1 := $(shell $(CC) -print-prog-name=cc1)
ARCH := $(shell $(CC) -Q -march=native --help=target | awk '$$1=="-march="{print $$2}')
TUNE := $(shell $(CC) -Q -march=native --help=target | awk '$$1=="-mtune="{print $$2}')
RUNTIME = -ffreestanding -fPIE -fno-asynchronous-unwind-tables -fno-stack-protector -fno-tree-loop-distribute-patterns -ffunction-sections -fdata-sections -fno-builtin -fwrapv -march=native -ffp-contract=off
PARTS = runtime/rt.o runtime/text.o runtime/vector.o $(patsubst %.c,runtime/%.o,$(wildcard tree.c reverse.c orbit.c))
all: raptorc rt.o boot.o kernel
kernel: kernel.cpp specialize.h unordered_fold.h image.h pipeline.h io/contract.h fusion.h kernel_elf.h kernel_cache.h kernel_replay.h optimal.h optimal_index.h syntax.h
	$(CXX) -std=c++17 -O2 -Wall -Wextra -s kernel.cpp -lcrypto -o kernel
raptorc: compiler.cpp wide.h syntax.h reduce.h direct.h rows.h Makefile $(wildcard lanes.h tree.h textopt.h bytescan.h stream.h optimal.h optimal_index.h reverse.h orbit.h)
	$(CXX) $(CXXFLAGS) -DRAPTOR_CC1='"$(CC1)"' -DRAPTOR_ARCH='"-march=$(ARCH)"' -DRAPTOR_TUNE='"-mtune=$(TUNE)"' -ffunction-sections -fdata-sections -Wl,--gc-sections -static-libstdc++ -static-libgcc compiler.cpp -o raptorc.next
	strip --strip-all raptorc.next
	mv -f raptorc.next raptorc
runtime/%.o: %.c rt.h
	mkdir -p runtime
	$(CC) -O3 $(RUNTIME) -c $< -o $@
rt.o: $(PARTS)
	ld -r $^ -o $@
boot.o: boot.s
	as --64 $< -o $@
clean:
	rm -f io/*.rti io/*.o kernel raptorc raptorc.next rt.o boot.o $(PARTS)
.PHONY: clean all

.PHONY: pipelines
pipelines: kernel io/gzword.o io/sql.o io/av.o io/gz.o io/members.o io/fastgz.o io/sqlite3.o
DEFLATE = ../../upstream/deflate
io/fastgz.o: io/level1.h $(wildcard $(DEFLATE)/*.h $(DEFLATE)/lib/*.h $(DEFLATE)/lib/x86/*.h)
IO_OPT = -O3
io/%.o: io/%.c io/contract.h io/avprefix.h
	$(CC) -pthread -std=gnu11 $(IO_OPT) -march=native -fPIC -fwrapv -Wall -Wextra -ffunction-sections -fdata-sections -I../../upstream -c $< -o $@
io/sqlite3.o: io/sqlite_unix.c ../../upstream/sqlite3.c Makefile
	$(CC) -Os -ffunction-sections -fdata-sections -march=native -DSQLITE_THREADSAFE=1 -DSQLITE_DIRECT_OVERFLOW_READ=0 -DSQLITE_DEFAULT_MEMSTATUS=0 -DSQLITE_OMIT_LOAD_EXTENSION -fPIC -c $< -o $@

io/members.o io/gz.o: io/gzinput.h

.PHONY: images
images: pipelines io/gzword.rti io/sql.rti io/av.rti io/gz.rti io/members.rti io/fastgz.rti
io/sql.rti: io/sqlite3.o
io/sql.rti: LIBS = io/sqlite3.o -lm -ldl -pthread
io/av.rti: LIBS = -pthread -ldl -lcrypto -l:libdeflate.so.0
io/gz.rti io/gzword.rti: LIBS = -pthread -lz
io/fastgz.rti io/members.rti: LIBS = -pthread -lz -l:libdeflate.so.0
io/%.rti: io/%.o io/slots.S io/prepare.py Makefile
	python3 io/prepare.py $@ $(CC) $(LIBS)
io/av.o: io/lookahead.h io/png.h io/inflate.h
io/fastgz.o: io/segments.h io/inflate.h io/block.h io/gz.c io/gzinput.h
io/sql.o: io/scan.h io/partition.h
io/sql.o io/gz.o io/members.o io/av.o io/fastgz.o: io/parallel.h
io/fastgz.o io/gz.o: io/encode.h
io/members.o: io/block.h io/inflate.h io/release.h $(wildcard $(DEFLATE)/*.h $(DEFLATE)/lib/*.h) io/level1.h io/member_encoder.h
io/av.o io/fastgz.o io/members.o: io/scratch.h

# Private encoder for the checked strict level-one pipeline. The system
# library still supplies inflation and checksums. Keep private symbols hidden.
ZDIR = ../../upstream/zlib
io/word-%.o: $(ZDIR)/%.c $(wildcard $(ZDIR)/*.h) io/strict_match.h
	$(CC) -std=gnu11 -O3 -march=native -fPIC -fwrapv -fvisibility=hidden -DHAVE_HIDDEN -ffunction-sections -fdata-sections -c $< -o $@
io/queue_trees.o: IO_OPT += -DHAVE_HIDDEN -fvisibility=hidden
io/queue_trees.o: io/pack_bits.h $(ZDIR)/trees.c $(wildcard $(ZDIR)/*.h)
io/strict.o: IO_OPT += -DHAVE_HIDDEN -fvisibility=hidden
io/strict.o: io/tokenize.h io/gz.c io/gzinput.h io/encode.h io/parallel.h io/strict_match.h $(ZDIR)/deflate.c $(wildcard $(ZDIR)/*.h)
io/gzword.o: io/strict.o io/word-zutil.o io/queue_trees.o
	ld -r $^ -o $@
io/members.o io/fastgz.o: io/early.h io/private_decoder.h
