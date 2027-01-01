Q=../quickjs
FLAGS = -std=gnu11 -O3 -pipe --param ggc-min-expand=12 --param ggc-min-heapsize=16384 -D_GNU_SOURCE -DCONFIG_VERSION='"$(shell cat $(Q)/VERSION)"' -I$(Q) -ffunction-sections -fdata-sections
OBJECTS=quickjs.o libunicode.o libregexp.o dtoa.o cutils.o
all: validate validate.bin
$(OBJECTS): %.o: $(Q)/%.c $(wildcard $(Q)/*.h) Makefile
	gcc $(FLAGS) -c $< -o $@
validate: host.c $(OBJECTS)
	gcc $(FLAGS) host.c $(OBJECTS) -o $@ -s -Wl,--gc-sections -lm -pthread -lzstd
validate.js: bundle.py $(wildcard ../compact/certified/src/*.js) $(wildcard ../compact/certified/src/*.rap)
	python3 bundle.py
pack: host.c $(OBJECTS)
	gcc $(FLAGS) -DPACK host.c $(OBJECTS) -o $@ -s -Wl,--gc-sections -lm -pthread -lzstd
validate.bin: pack validate.js
	./pack --pack validate.js validate.bin
