CC ?= clang
CFLAGS ?= -std=gnu11 -O1 -g -Wall -Wextra -Wno-unused-parameter -Wno-missing-field-initializers -Wno-sign-compare
SRC = src/util.c src/lexer.c src/parser.c src/types.c src/check_decl.c src/check_stmt.c src/check_expr.c src/check_call.c src/check_pat.c src/check_par.c src/check_foreign.c src/prove.c src/emit_c.c src/main.c
OBJ = $(SRC:src/%.c=build/%.o)

all: build/csafe

build/csafe: $(OBJ)
	$(CC) $(CFLAGS) -o $@ $(OBJ) -lm

build/%.o: src/%.c src/*.h
	@mkdir -p build
	$(CC) $(CFLAGS) -c -o $@ $<

test: build/csafe
	./tests/run_tests.sh

# The second implementation: the same compiler with its parts written by hand in
# x86-64 assembly. Every asm/NAME.asm stands in for src/NAME.c; parts not yet
# written in assembly are still taken from the C sources, so the result can be
# tested at every step. tests/compare_compilers.sh checks that the two compilers
# give the same output, byte for byte.
ASM_UNITS = $(wildcard asm/*.asm)
ASM_NAMES = $(ASM_UNITS:asm/%.asm=%)
ASM_OBJ = $(ASM_NAMES:%=build/asm/%.o)
C_REST = $(filter-out $(ASM_NAMES:%=build/%.o),$(OBJ))

asm: build/csafe-asm

build/csafe-asm: $(ASM_OBJ) $(C_REST)
	$(CC) $(CFLAGS) -no-pie -o $@ $(ASM_OBJ) $(C_REST) -lm

build/asm/%.o: asm/%.asm $(wildcard asm/*.inc)
	@mkdir -p build/asm
	nasm -f elf64 -g -F dwarf -I asm/ -o $@ $<

compare: build/csafe build/csafe-asm
	./tests/compare_compilers.sh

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

clean:
	rm -rf build

.PHONY: all test clean asm compare asm-check asm-layouts
