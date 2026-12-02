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

clean:
	rm -rf build

.PHONY: all test clean
