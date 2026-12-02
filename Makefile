CC ?= clang
CFLAGS ?= -std=gnu11 -O1 -g -Wall -Wextra -Wno-unused-parameter -Wno-missing-field-initializers -Wno-sign-compare
SRC = src/util.c src/lexer.c src/parser.c src/types.c src/check_decl.c src/check_stmt.c src/check_expr.c src/check_call.c src/check_pat.c src/prove.c src/emit_c.c \
      src/x64_enc.c src/x64_types.c src/x64_gen.c src/x64_elf.c src/main.c
OBJ = $(SRC:src/%.c=build/%.o)
# the run-time image that programs built with `--backend native` start from
RT_CC ?= clang
RT_IMAGE = build/csafe_rt.bin

all: build/csafe $(RT_IMAGE)

build/csafe: $(OBJ)
	$(CC) $(CFLAGS) -o $@ $(OBJ) -lm

build/%.o: src/%.c src/*.h
	@mkdir -p build
	$(CC) $(CFLAGS) -c -o $@ $<

$(RT_IMAGE): runtime/native_rt.c runtime/csafe_rt.h src/x64_abi.h
	@mkdir -p build
	$(RT_CC) -std=gnu11 -O2 -w -static -fno-pie -Iruntime -o $@ runtime/native_rt.c -lm

# a checking variant: every block from malloc, and CSN_ALLOC_REPORT=1 prints how many are alive at exit
# (use it with CSAFE_NATIVE_RT=build/csafe_rt_debug.bin)
build/csafe_rt_debug.bin: runtime/native_rt.c runtime/csafe_rt.h src/x64_abi.h
	@mkdir -p build
	$(RT_CC) -std=gnu11 -O1 -g -w -static -fno-pie -DCSN_DEBUG_ALLOC -Iruntime -o $@ runtime/native_rt.c -lm

test: all
	./tests/run_tests.sh

clean:
	rm -rf build

.PHONY: all test clean
