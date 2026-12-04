# any C compiler: the compiler's output does not depend on which one builds it
CC ?= cc
CFLAGS ?= -std=gnu11 -O1 -g -Wall -Wextra -Wno-unused-parameter -Wno-missing-field-initializers -Wno-sign-compare
SRC = src/util.c src/lexer.c src/parser.c src/types.c src/check_decl.c src/check_stmt.c src/check_expr.c src/check_call.c src/check_pat.c src/check_par.c src/check_foreign.c src/check_near.c src/prove.c src/z3.c src/stop_values.c src/emit_c.c \
      src/x64_enc.c src/x64_types.c src/x64_gen.c src/x64_elf.c src/tools.c src/main.c
OBJ = $(SRC:src/%.c=build/%.o)
# the run-time image that programs built with `--backend native` start from
# (static, with the thread library in it: parallel forms run on worker threads)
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
	$(RT_CC) -std=gnu11 -O2 -w -static -fno-pie -pthread -Iruntime -o $@ runtime/native_rt.c -lm

# a checking variant: every block from malloc, and CSN_ALLOC_REPORT=1 prints how many are alive at exit
# (use it with CSAFE_NATIVE_RT=build/csafe_rt_debug.bin)
build/csafe_rt_debug.bin: runtime/native_rt.c runtime/csafe_rt.h src/x64_abi.h
	@mkdir -p build
	$(RT_CC) -std=gnu11 -O1 -g -w -static -fno-pie -pthread -DCSN_DEBUG_ALLOC -Iruntime -o $@ runtime/native_rt.c -lm

test: all
	./tests/run_tests.sh

# every set-up the tests are kept passing in: both code generators, each also with
# the calls recorded, and with proved obligations tested anyway
test-all: all
	./tests/run_tests.sh
	CSAFE_FLAGS="--backend native" ./tests/run_tests.sh
	CSAFE_FLAGS="--trace" ./tests/run_tests.sh
	CSAFE_FLAGS="--backend native --trace" ./tests/run_tests.sh
	CSAFE_FLAGS="--checked" ./tests/run_tests.sh
	$(MAKE) lib-check
	$(MAKE) docs-check

# every declaration of every standard library module is checked, used by a program or not
# (a generic function is checked for each type it is used with, so only through the tests)
lib-check: all
	@mkdir -p build
	@{ for m in $(filter-out prelude,$(notdir $(basename $(wildcard lib/*.csafe)))); do echo "import $$m;"; done; echo "void main() {}"; } > build/lib_check.csafe
	cd build && ./csafe check --library --quiet lib_check.csafe && echo "the standard library checks"

# docs/TOUR.md is written from the programs tests/run/tour_*.csafe, and the colouring
# files in editor/ from the compiler's reserved words
docs: all
	python3 tools/make_tour.py
	python3 tools/make_grammar.py

docs-check: all
	python3 tools/make_tour.py --check
	python3 tools/make_grammar.py --check

# `make install` puts the compiler, the standard library and the run-time library
# under $(PREFIX)/lib/csafe, laid out as in this directory (the compiler finds the
# other two from its own place), and a link to the compiler in $(PREFIX)/bin.
PREFIX ?= /usr/local
INSTALL_DIR = $(DESTDIR)$(PREFIX)/lib/csafe

install: all
	install -d $(INSTALL_DIR)/build $(INSTALL_DIR)/lib $(INSTALL_DIR)/runtime $(DESTDIR)$(PREFIX)/bin
	install -m 755 build/csafe $(RT_IMAGE) $(INSTALL_DIR)/build
	install -m 644 lib/*.csafe $(INSTALL_DIR)/lib
	install -m 644 runtime/csafe_rt.h $(INSTALL_DIR)/runtime
	ln -sf ../lib/csafe/build/csafe $(DESTDIR)$(PREFIX)/bin/csafe

uninstall:
	rm -rf $(INSTALL_DIR)
	rm -f $(DESTDIR)$(PREFIX)/bin/csafe

# Build and run the programs in examples/ with both back ends and compare their output
examples: all
	./examples/run.sh

# The second implementation: the same compiler with its parts written by hand in
# x86-64 assembly. Every asm/NAME.asm stands in for src/NAME.c; parts not yet
# written in assembly are still taken from the C sources, so the result can be
# tested at every step. tests/compare_compilers.sh checks that the two compilers
# give the same output, byte for byte.
# FROZEN: the assembly sources follow src/ as it was at commit 130f0fe and are no
# longer kept up. `make asm` still builds them; `compare`, `fuzz` and `asm-check`
# report what has changed in src/ since (see asm/README.md).
ASM_UNITS = $(wildcard asm/*.asm)
ASM_NAMES = $(ASM_UNITS:asm/%.asm=%)
ASM_OBJ = $(ASM_NAMES:%=build/asm/%.o)
# (tools.c came after the freeze: the assembly main.asm does not call it)
C_REST = $(filter-out $(ASM_NAMES:%=build/%.o) build/tools.o,$(OBJ))

asm: build/csafe-asm

build/csafe-asm: $(ASM_OBJ) $(C_REST)
	$(CC) $(CFLAGS) -no-pie -o $@ $(ASM_OBJ) $(C_REST) -lm

build/asm/%.o: asm/%.asm $(wildcard asm/*.inc)
	@mkdir -p build/asm
	nasm -f elf64 -g -F dwarf -I asm/ -o $@ $<

compare: build/csafe build/csafe-asm
	./tests/compare_compilers.sh

# the same comparison on random programs (tests/fuzz_compare.sh COUNT FIRST-SEED for more)
fuzz: build/csafe build/csafe-asm
	./tests/fuzz_compare.sh

# asm/layouts.inc holds the structure layouts and enumeration values the assembly
# sources use. It is produced from the C headers; asm-check fails if it is out of date.
asm-layouts:
	@mkdir -p build
	python3 tools/gen_layouts.py
	$(CC) -std=gnu11 -Isrc -o build/gen_layouts asm/gen_layouts.c
	build/gen_layouts > asm/layouts.inc

asm-check:
	@mkdir -p build
	@python3 tools/gen_layouts.py && $(CC) -std=gnu11 -Isrc -o build/gen_layouts asm/gen_layouts.c && build/gen_layouts | cmp -s - asm/layouts.inc \
		&& echo "asm/layouts.inc matches the C headers" || { echo "asm/layouts.inc is out of date: run make asm-layouts"; exit 1; }
	@$(CC) -std=gnu11 -Isrc -o build/check_x64_inc asm/check_x64_inc.c && build/check_x64_inc asm/x64.inc
	@$(CC) -std=gnu11 -Isrc -o build/check_x64_gen_defs asm/check_x64_gen_defs.c && build/check_x64_gen_defs asm/x64_gen_defs.inc

# every test program must give back all its memory, under both code generators
leaks: all build/csafe_rt_debug.bin
	./tests/leaks.sh

clean:
	rm -rf build

.PHONY: all test test-all lib-check docs docs-check examples install uninstall clean asm compare asm-check asm-layouts leaks fuzz
