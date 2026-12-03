; main.asm: the `csafe` command (replaces src/main.c): reads the command line, checks and
; proves the program, then either writes a native executable or generates C and has the C
; compiler build it, and for `run` starts the result.
;
; Everything but main is local to this file. Local helpers use the System V convention.
; The state of one run (file name, options, ...) lives in a stack structure of main, the
; Opts of main_macros.inc, which the helpers get by pointer; in the C version these are
; local variables of the one big main function. Frames: rsp is 16-byte aligned at every
; call; after `push rbp` and five callee-saved registers (six pushes) a function takes
; `sub rsp, N` with N = 8 mod 16.

%include "layouts.inc"
%include "macros.inc"
%include "main_macros.inc"

default rel
bits 64

extern xalloc, xgrow, xstrndup, xfmt, fatal, show_warnings
extern check_program, prove_program, prove_report, emit_c_program
extern rt_load_image, x64_build
extern lib_dir, quiet_warnings, opt_strict, opt_checked, opt_leak_check, opt_no_prove
extern message_color, message_json
extern program_uses_python, program_uses_threads, foreign_imports, foreign_cpp_source
extern strcmp, strlen, strrchr, strtok, atoi, getenv, readlink, dirname
extern fork, execvp, waitpid, _exit, exit, unlink, close, prctl, signal
extern mkstemp, mkstemps, fopen, fdopen, fwrite, fclose, fflush, fgets, popen, pclose
extern fprintf, stderr, stdout

global main

section .rodata
s_usage:
    db "usage:", 10
    db "  csafe build FILE.csafe [-o OUT]   build an executable", 10
    db "  csafe run FILE.csafe [ARGS...]    build and run", 10
    db "  csafe check FILE.csafe            check only, build nothing", 10
    db "options:", 10
    db "  --backend B     `c` (the default): generate C and build it with clang;", 10
    db "                  `native`: write the x86-64 executable directly, with no other tool", 10
    db "  --emit-c PATH   also keep the generated C at PATH", 10
    db "  --opt N         C optimization level 0-3 (default 2)", 10
    db "  --quiet         do not print warnings", 10
    db "  --color WHEN    colour in messages: `auto` (the default: only on a terminal), `always`, `never`", 10
    db "  --messages HOW  `text` (the default), or `json`: one JSON object per message, for editors", 10
    db "  --explain       print what was proved and what is still checked at run time", 10
    db "  --strict        every obligation must be proved", 10
    db "  --checked       test proved obligations at run time anyway (to check the prover)", 10
    db "  --no-prove      skip the prover: every obligation is checked at run time", 10
    db 0
; commands and options
s_build:        db "build", 0
s_run:          db "run", 0
s_check:        db "check", 0
s_o:            db "-o", 0
s_emit_c:       db "--emit-c", 0
s_backend:      db "--backend", 0
s_native:       db "native", 0
s_c:            db "c", 0
s_opt:          db "--opt", 0
s_quiet:        db "--quiet", 0
s_color:        db "--color", 0
s_always:       db "always", 0
s_never:        db "never", 0
s_auto:         db "auto", 0
s_messages:     db "--messages", 0
s_json:         db "json", 0
s_text:         db "text", 0
s_explain:      db "--explain", 0
s_strict:       db "--strict", 0
s_checked:      db "--checked", 0
s_leak_check:   db "--leak-check", 0
s_no_prove:     db "--no-prove", 0
; environment variables and paths
s_proc_self_exe: db "/proc/self/exe", 0
s_env_lib:      db "CSAFE_LIB", 0
s_env_runtime:  db "CSAFE_RUNTIME", 0
s_env_native_rt: db "CSAFE_NATIVE_RT", 0
s_env_cc:       db "CSAFE_CC", 0
s_env_cxx:      db "CSAFE_CXX", 0
s_env_cflags:   db "CSAFE_CFLAGS", 0
s_env_pycfg:    db "CSAFE_PYTHON_CONFIG", 0
s_clang:        db "clang", 0
s_clangxx:      db "clang++", 0
s_pycfg:        db "python3-config", 0
s_includes:     db "--includes", 0
s_ldflags:      db "--embed --ldflags", 0
; arguments handed to the C compilers
s_std_gnu11:    db "-std=gnu11", 0
s_std_cpp17:    db "-std=c++17", 0
s_w:            db "-w", 0
s_dash_c:       db "-c", 0
s_dash_o:       db "-o", 0
s_lstdcpp:      db "-lstdc++", 0
s_lm:           db "-lm", 0
s_pthread:      db "-pthread", 0
; formats
f_lib:          db "%s/lib", 0
f_runtime:      db "%s/runtime", 0
f_native_rt:    db "%s/csafe_rt.bin", 0
f_opt:          db "-O%d", 0
f_inc:          db "-I%s", 0
f_link:         db "-l%s", 0
f_ss:           db "%s %s", 0
s_wb:           db "wb", 0
s_r:            db "r", 0
s_space:        db " ", 0
s_blanks:       db " ", 9, 10, 0
; messages
m_cannot_start: db "cannot start `%s`", 0
m_cannot_run:   db "csafe: cannot run `%s`", 10, 0
m_color:        db "unknown `--color` setting `%s` (use `auto`, `always` or `never`)", 0
m_messages:     db "unknown `--messages` setting `%s` (use `text` or `json`)", 0
m_no_install:   db "cannot find where the compiler is installed", 0
m_leak_native:  db "`--leak-check` needs `--backend c`: the native code generator does not count objects", 0
m_no_tmp:       db "cannot create a temporary file", 0
m_cannot_write: db "cannot write `%s`", 0
m_python_dev:   db "`import python` needs Python's development files; `%s` did not answer (set CSAFE_PYTHON_CONFIG to the right command)", 0
m_cpp_refused:  db "the C++ compiler refused the code for the `import cpp` declarations; its messages are above", 0
m_c_refused:    db "the C compiler refused the program; if its messages above are about the `import c` declarations, they do not match the header", 0
m_c_failed:     db "the C compiler failed on the generated program; this is a bug in csafe (keep the C with --emit-c to inspect it)", 0
; the templates of the temporary file names, padded to 24 bytes
align 8
tpl_run:        db "/tmp/csafe_run_XXXXXX", 0, 0, 0
tpl_c:          db "/tmp/csafe_XXXXXX.c", 0, 0, 0, 0, 0
tpl_cpp:        db "/tmp/csafe_XXXXXX.cpp", 0, 0, 0
tpl_obj:        db "/tmp/csafe_XXXXXX.o", 0, 0, 0, 0, 0

section .bss
stop_remove:    resq 2              ; temporary files to remove if a signal stops the compiler

section .text

; static _Noreturn void usage(void)
;   Prints the usage text on stderr and ends the run with status 2.
usage:
    sub rsp, 8
    mov rdi, [stderr]
    lea rsi, [s_usage]
    xor eax, eax
    ccall fprintf
    mov edi, 2
    ccall exit

; static void strvec_push(VEC(char *) *v, char *s)      rdi = v, rsi = s
;   vec_push(*v, s): capacity 8, then doubling, grown with xgrow.
;   rbx = v, r12 = s, r13d = the new capacity
strvec_push:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov eax, [rbx+Vec_len]
    cmp eax, [rbx+Vec_cap]
    jne .room
    mov r13d, [rbx+Vec_cap]
    add r13d, r13d
    jne .grow
    mov r13d, 8
.grow:
    mov rdi, [rbx+Vec_data]
    mov esi, [rbx+Vec_cap]
    shl rsi, 3
    mov edx, r13d
    shl rdx, 3
    call xgrow
    mov [rbx+Vec_data], rax
    mov [rbx+Vec_cap], r13d
.room:
    movsxd rax, dword [rbx+Vec_len]
    mov rdx, [rbx+Vec_data]
    mov [rdx+rax*8], r12
    inc dword [rbx+Vec_len]
    pop r13
    pop r12
    pop rbx
    ret

; static void on_stop(int sig)      edi = the signal that is stopping the compiler
;   Removes the temporary files noted in stop_remove, then leaves with 128 + sig.
;   ebx = sig
on_stop:
    push rbx
    mov ebx, edi
    mov rdi, [stop_remove]
    test rdi, rdi
    je .second
    ccall unlink
.second:
    mov rdi, [stop_remove+8]
    test rdi, rdi
    je .leave
    ccall unlink
.leave:
    lea edi, [rbx+128]
    ccall _exit

; static void remove_if_stopped(int slot, const char *path)      edi = slot (0 or 1), rsi = path
;   Notes a temporary file to remove if SIGTERM or SIGINT stops the compiler.
remove_if_stopped:
    sub rsp, 8
    movsxd rdi, edi
    lea rax, [stop_remove]
    mov [rax+rdi*8], rsi
    mov edi, 15                       ; SIGTERM
    lea rsi, [on_stop]
    ccall signal
    mov edi, 2                        ; SIGINT
    lea rsi, [on_stop]
    ccall signal
    add rsp, 8
    ret

; static int run_wait(char **argv)      rdi = argv (NULL-terminated)
;   Starts argv[0] (searching PATH) with those arguments, waits for it, and returns its
;   exit status (128 + the signal number when a signal ended it).
;   rbx = argv, [rbp-24] = the wait status
run_wait:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    sub rsp, 16
    mov rbx, rdi
    ccall fork
    test eax, eax
    js .cannot_start
    jne .parent
    mov edi, 1                        ; the child: prctl(PR_SET_PDEATHSIG, SIGTERM), so that
    mov esi, 15                       ; what the compiler started stops if the compiler is killed
    xor eax, eax
    ccall prctl
    mov rdi, [rbx]
    mov rsi, rbx
    ccall execvp
    mov rdi, [stderr]
    lea rsi, [m_cannot_run]
    mov rdx, [rbx]
    xor eax, eax
    ccall fprintf
    mov edi, 127
    ccall _exit
.cannot_start:
    lea rdi, [m_cannot_start]
    mov rsi, [rbx]
    xor eax, eax
    call fatal
.parent:
    mov edi, eax                      ; waitpid(pid, &status, 0)
    lea rsi, [rbp-24]
    xor edx, edx
    ccall waitpid
    mov eax, [rbp-24]
    mov ecx, eax
    and ecx, 0x7f
    jne .not_exited                   ; WIFEXITED: no signal bits
    shr eax, 8                        ; WEXITSTATUS
    and eax, 0xff
    jmp .out
.not_exited:
    cmp ecx, 0x7f                     ; stopped, not signalled: 128 + 0
    jne .signalled
    mov eax, 128
    jmp .out
.signalled:
    lea eax, [rcx+128]                ; 128 + WTERMSIG
.out:
    lea rsp, [rbp-16]
    pop r12
    pop rbx
    pop rbp
    ret

; static void choose_out(Opts *o)      rdi = o
;   Without -o: for `run` a temporary file (o->tmp_exe, made by mkstemp), else the file's
;   name without directory and extension.   rbx = o, r12 = the file's base name
choose_out:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    cmp qword [rbx+O_out], 0
    jne .done
    cmp byte [rbx+O_is_run], 0
    je .named
    lea rdi, [rbx+O_tmp_exe]
    ccall mkstemp
    test eax, eax
    jns .created
    lea rdi, [m_no_tmp]
    xor eax, eax
    call fatal
.created:
    mov edi, eax
    ccall close
    lea rax, [rbx+O_tmp_exe]
    mov [rbx+O_out], rax
    mov edi, 1
    mov rsi, rax
    call remove_if_stopped
    jmp .done
.named:
    mov rdi, [rbx+O_file]             ; base = after the last '/'
    mov esi, '/'
    ccall strrchr
    test rax, rax
    je .no_slash
    inc rax
    jmp .have_base
.no_slash:
    mov rax, [rbx+O_file]
.have_base:
    mov r12, rax
    mov rdi, r12                      ; dot = the last '.' of the base
    mov esi, '.'
    ccall strrchr
    test rax, rax
    je .no_dot
    sub rax, r12
    mov rsi, rax
    jmp .copy
.no_dot:
    mov rdi, r12
    ccall strlen
    mov rsi, rax
.copy:
    mov rdi, r12
    call xstrndup
    mov [rbx+O_out], rax
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static int run_out(Opts *o)      rdi = o
;   `run`: starts the program that was built, with the arguments after the file name,
;   then removes the temporary file, and returns its exit status.
;   rbx = o, r12 = rargv, r13d = i
run_out:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov eax, [rbx+O_argc]             ; rargv = xalloc(8 * (argc - rest + 2))
    sub eax, [rbx+O_rest]
    add eax, 2
    movsxd rdi, eax
    shl rdi, 3
    call xalloc
    mov r12, rax
    mov rax, [rbx+O_out]
    mov [r12], rax
    mov r13d, [rbx+O_rest]
.args:
    cmp r13d, [rbx+O_argc]
    jge .start
    mov rax, [rbx+O_argv]
    mov rax, [rax+r13*8]
    mov ecx, r13d
    sub ecx, [rbx+O_rest]
    mov [r12+rcx*8+8], rax
    inc r13d
    jmp .args
.start:
    mov rdi, r12
    call run_wait
    mov r13d, eax
    lea rdi, [rbx+O_tmp_exe]
    ccall unlink
    mov eax, r13d
    pop r13
    pop r12
    pop rbx
    ret

; static int build_native(Opts *o)      rdi = o
;   --backend native: loads the run-time image, writes the executable directly and, for
;   `run`, starts it.
build_native:
    push rbx
    mov rbx, rdi
    lea rdi, [s_env_native_rt]
    ccall getenv
    test rax, rax
    jne .have_image
    lea rdi, [f_native_rt]
    mov rsi, [rbx+O_exe_dir]
    xor eax, eax
    call xfmt
.have_image:
    mov rdi, rax
    call rt_load_image
    mov rdi, rbx
    call choose_out
    mov rdi, [rbx+O_out]
    call x64_build
    xor eax, eax
    cmp byte [rbx+O_is_run], 0
    je .out
    mov rdi, rbx
    call run_out
.out:
    pop rbx
    ret

; static void python_flags(VEC(char *) *cargs, VEC(char *) *pylibs)      rdi, rsi
;   Asks python3-config (or $CSAFE_PYTHON_CONFIG) for the include flags, which go to the
;   C compiler's arguments, and for the link flags, which go to pylibs.
;   rbx = cargs, r12 = pylibs, r13 = the config command, r14d = pass, r15 = the pipe
;   [rbp-48] = got (some flag was read), [rsp .. rsp+4096) = the line read
python_flags:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 4120
    mov rbx, rdi
    mov r12, rsi
    lea rdi, [s_env_pycfg]
    ccall getenv
    test rax, rax
    jne .have_cfg
    lea rax, [s_pycfg]
.have_cfg:
    mov r13, rax
    xor r14d, r14d
.pass:
    cmp r14d, 2
    jge .out
    lea rdi, [f_ss]                   ; popen("<cfg> --includes" / "<cfg> --embed --ldflags")
    mov rsi, r13
    lea rdx, [s_includes]
    test r14d, r14d
    je .command
    lea rdx, [s_ldflags]
.command:
    xor eax, eax
    call xfmt
    mov rdi, rax
    lea rsi, [s_r]
    ccall popen
    mov r15, rax
    mov dword [rbp-48], 0
    test r15, r15
    je .checked
.read_line:
    mov rdi, rsp
    mov esi, 4096
    mov rdx, r15
    ccall fgets
    test rax, rax
    je .closed
    mov rdi, rsp                      ; copy = xstrndup(line, strlen(line))
    ccall strlen
    mov rsi, rax
    mov rdi, rsp
    call xstrndup
    mov rdi, rax
    lea rsi, [s_blanks]
    ccall strtok
.token:
    test rax, rax
    je .read_line
    mov dword [rbp-48], 1
    mov rsi, rax
    mov rdi, rbx                      ; the include flags to cargs, the link flags to pylibs
    test r14d, r14d
    cmovne rdi, r12
    call strvec_push
    xor edi, edi
    lea rsi, [s_blanks]
    ccall strtok
    jmp .token
.closed:
    mov rdi, r15
    ccall pclose
.checked:
    cmp dword [rbp-48], 0
    jne .next_pass
    lea rdi, [m_python_dev]
    mov rsi, r13
    xor eax, eax
    call fatal
.next_pass:
    inc r14d
    jmp .pass
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static int build_c(Opts *o)      rdi = o
;   --backend c: writes the generated C, runs the C compiler on it (and the C++ compiler
;   on the wrapper of `import cpp`), and for `run` starts the result.
;   rbx = o, r12 = a pointer or FILE, r13d = i, r14d = k, r15 = an ImportDecl
;   [rbp-64] = VEC cargs, [rbp-80] = VEC pylibs, [rbp-104] = tmp_c, [rbp-128] = tmp_cpp,
;   [rbp-152] = tmp_obj, [rbp-160] = cpath, [rbp-168] = the C text, [rbp-176] = cc,
;   [rsp .. rsp+80) = the arguments of the C++ compiler
build_c:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 216
    mov rbx, rdi
    call emit_c_program
    mov [rbp-168], rax
    lea rdi, [rbp-104]                ; char tmp_c[] = "/tmp/csafe_XXXXXX.c"
    lea rsi, [tpl_c]
    mov ecx, 3
    rep movsq
    mov rax, [rbx+O_emit]             ; cpath = emit_path, or a temporary file
    mov [rbp-160], rax
    test rax, rax
    jne .have_cpath
    lea rdi, [rbp-104]
    mov esi, 2
    ccall mkstemps
    test eax, eax
    jns .tmp_c_made
    lea rdi, [m_no_tmp]
    xor eax, eax
    call fatal
.tmp_c_made:
    mov edi, eax
    ccall close
    lea rax, [rbp-104]
    mov [rbp-160], rax
    xor edi, edi
    mov rsi, rax
    call remove_if_stopped
.have_cpath:
    mov rdi, [rbp-160]
    lea rsi, [s_wb]
    ccall fopen
    mov r12, rax
    test rax, rax
    jne .opened
    lea rdi, [m_cannot_write]
    mov rsi, [rbp-160]
    xor eax, eax
    call fatal
.opened:
    mov rdi, [rbp-168]                ; fwrite(c, 1, strlen(c), f)
    ccall strlen
    mov rdi, [rbp-168]
    mov esi, 1
    mov rdx, rax
    mov rcx, r12
    ccall fwrite
    mov rdi, r12
    ccall fclose
    xor eax, eax
    cmp byte [rbx+O_is_check], 0      ; `check --emit-c PATH`: the C is written, stop here
    jne .out
    mov rdi, rbx
    call choose_out
    lea rdi, [s_env_cc]               ; cc = $CSAFE_CC or "clang"
    ccall getenv
    test rax, rax
    jne .have_cc
    lea rax, [s_clang]
.have_cc:
    mov [rbp-176], rax
    xor eax, eax                      ; cargs = {0}, pylibs = {0}
    mov [rbp-64], rax
    mov [rbp-56], rax
    mov [rbp-80], rax
    mov [rbp-72], rax
    lea rdi, [rbp-64]                 ; cc -std=gnu11 -O<opt> -w -I<runtime>
    mov rsi, [rbp-176]
    call strvec_push
    lea rdi, [rbp-64]
    lea rsi, [s_std_gnu11]
    call strvec_push
    lea rdi, [f_opt]
    mov esi, [rbx+O_opt]
    xor eax, eax
    call xfmt
    lea rdi, [rbp-64]
    mov rsi, rax
    call strvec_push
    lea rdi, [rbp-64]
    lea rsi, [s_w]
    call strvec_push
    lea rdi, [f_inc]
    mov rsi, [rbx+O_rt_dir]
    xor eax, eax
    call xfmt
    lea rdi, [rbp-64]
    mov rsi, rax
    call strvec_push
    lea rdi, [s_env_cflags]           ; extra flags for the C compiler, e.g. sanitizers
    ccall getenv
    test rax, rax
    je .no_extra
    mov r12, rax
    mov rdi, rax
    ccall strlen
    mov rsi, rax
    mov rdi, r12
    call xstrndup
    mov rdi, rax
    lea rsi, [s_space]
    ccall strtok
.extra_token:
    test rax, rax
    je .no_extra
    mov rsi, rax
    lea rdi, [rbp-64]
    call strvec_push
    xor edi, edi
    lea rsi, [s_space]
    ccall strtok
    jmp .extra_token
.no_extra:
    cmp byte [program_uses_python], 0
    je .no_python
    lea rdi, [rbp-64]
    lea rsi, [rbp-80]
    call python_flags
.no_python:
    lea rdi, [rbp-128]                ; char tmp_cpp[] = "...cpp", tmp_obj[] = "...o"
    lea rsi, [tpl_cpp]
    mov ecx, 3
    rep movsq
    lea rdi, [rbp-152]
    lea rsi, [tpl_obj]
    mov ecx, 3
    rep movsq
    cmp dword [foreign_imports+Vec_len], 0    ; foreign code: headers next to the program are found
    je .no_foreign_dir
    mov rdi, [rbx+O_file]
    ccall strlen
    mov rsi, rax
    mov rdi, [rbx+O_file]
    call xstrndup
    mov rdi, rax
    ccall dirname
    mov rsi, rax
    lea rdi, [f_inc]
    xor eax, eax
    call xfmt
    lea rdi, [rbp-64]
    mov rsi, rax
    call strvec_push
.no_foreign_dir:
    lea rdi, [rbp-64]                 ; the generated C file
    mov rsi, [rbp-160]
    call strvec_push
    cmp qword [foreign_cpp_source], 0
    je .no_cpp

    ; the C++ wrapper: written to a temporary file, built to an object file
    lea rdi, [rbp-128]
    mov esi, 4
    ccall mkstemps
    test eax, eax
    jns .cpp_made
    lea rdi, [m_no_tmp]
    xor eax, eax
    call fatal
.cpp_made:
    mov edi, eax
    lea rsi, [s_wb]
    ccall fdopen
    mov r12, rax
    mov rdi, [foreign_cpp_source]
    ccall strlen
    mov rdi, [foreign_cpp_source]
    mov esi, 1
    mov rdx, rax
    mov rcx, r12
    ccall fwrite
    mov rdi, r12
    ccall fclose
    lea rdi, [rbp-152]
    mov esi, 2
    ccall mkstemps
    test eax, eax
    jns .obj_made
    lea rdi, [m_no_tmp]
    xor eax, eax
    call fatal
.obj_made:
    mov edi, eax
    ccall close
    lea rdi, [s_env_cxx]              ; cxx = $CSAFE_CXX or "clang++"
    ccall getenv
    test rax, rax
    jne .have_cxx
    lea rax, [s_clangxx]
.have_cxx:
    mov r12, rax
    mov [rsp], r12                    ; xargs = { cxx, "-std=c++17", "-O<opt>", "-w",
    lea rax, [s_std_cpp17]            ;           "-I<dir of file>", "-c", tmp_cpp, "-o", tmp_obj, NULL }
    mov [rsp+8], rax
    lea rdi, [f_opt]
    mov esi, [rbx+O_opt]
    xor eax, eax
    call xfmt
    mov [rsp+16], rax
    lea rax, [s_w]
    mov [rsp+24], rax
    mov rdi, [rbx+O_file]
    ccall strlen
    mov rsi, rax
    mov rdi, [rbx+O_file]
    call xstrndup
    mov rdi, rax
    ccall dirname
    mov rsi, rax
    lea rdi, [f_inc]
    xor eax, eax
    call xfmt
    mov [rsp+32], rax
    lea rax, [s_dash_c]
    mov [rsp+40], rax
    lea rax, [rbp-128]
    mov [rsp+48], rax
    lea rax, [s_dash_o]
    mov [rsp+56], rax
    lea rax, [rbp-152]
    mov [rsp+64], rax
    mov qword [rsp+72], 0
    mov rdi, rsp
    call run_wait
    mov r12d, eax
    lea rdi, [rbp-128]
    ccall unlink
    test r12d, r12d
    je .cxx_ok
    lea rdi, [rbp-152]
    ccall unlink
    lea rdi, [m_cpp_refused]
    xor eax, eax
    call fatal
.cxx_ok:
    lea rdi, [rbp-64]
    lea rsi, [rbp-152]
    call strvec_push
    lea rdi, [rbp-64]
    lea rsi, [s_lstdcpp]
    call strvec_push
.no_cpp:
    lea rdi, [rbp-64]                 ; -o <out>
    lea rsi, [s_dash_o]
    call strvec_push
    lea rdi, [rbp-64]
    mov rsi, [rbx+O_out]
    call strvec_push
    xor r13d, r13d                    ; -l<lib> for every library of every foreign import
.import_loop:
    cmp r13d, [foreign_imports+Vec_len]
    jge .imports_done
    mov rax, [foreign_imports+Vec_data]
    mov r15, [rax+r13*8]
    xor r14d, r14d
.link_loop:
    cmp r14d, [r15+ImportDecl.nlinks]
    jge .next_import
    lea rdi, [f_link]
    mov rax, [r15+ImportDecl.links]
    mov rsi, [rax+r14*8]
    xor eax, eax
    call xfmt
    lea rdi, [rbp-64]
    mov rsi, rax
    call strvec_push
    inc r14d
    jmp .link_loop
.next_import:
    inc r13d
    jmp .import_loop
.imports_done:
    xor r13d, r13d                    ; the link flags of Python
.pylib_loop:
    cmp r13d, [rbp-72]
    jge .pylibs_done
    mov rax, [rbp-80]
    mov rsi, [rax+r13*8]
    lea rdi, [rbp-64]
    call strvec_push
    inc r13d
    jmp .pylib_loop
.pylibs_done:
    lea rdi, [rbp-64]
    lea rsi, [s_lm]
    call strvec_push
    cmp byte [program_uses_threads], 0
    je .no_threads
    lea rdi, [rbp-64]
    lea rsi, [s_pthread]
    call strvec_push
.no_threads:
    lea rdi, [rbp-64]
    xor esi, esi
    call strvec_push
    mov rdi, [rbp-64]
    call run_wait
    mov r13d, eax                     ; rc
    cmp qword [rbx+O_emit], 0
    jne .keep_c
    lea rdi, [rbp-104]
    ccall unlink
    mov qword [stop_remove], 0
.keep_c:
    cmp qword [foreign_cpp_source], 0
    je .no_obj
    lea rdi, [rbp-152]
    ccall unlink
.no_obj:
    test r13d, r13d
    je .built
    cmp byte [rbx+O_is_run], 0        ; `run`: the temporary executable is not left behind
    je .report_failure
    lea rdi, [rbx+O_tmp_exe]
    ccall unlink
.report_failure:
    cmp dword [foreign_imports+Vec_len], 0
    je .generic_failure
    lea rdi, [m_c_refused]
    xor eax, eax
    call fatal
.generic_failure:
    lea rdi, [m_c_failed]
    xor eax, eax
    call fatal
.built:
    xor eax, eax
    cmp byte [rbx+O_is_run], 0
    je .out
    mov rdi, rbx
    call run_out
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; int main(int argc, char **argv)      edi = argc, rsi = argv
;   rbx = argv, r12d = argc, r13d = i, r14 = the Opts at [rbp-144], r15 = the argument
;   being looked at, later the root directory; [rsp .. rsp+4096) = the compiler's own path
main:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 4200
    mov r12d, edi
    mov rbx, rsi
    lea r14, [rbp-144]
    mov rdi, r14                      ; Opts = zeroed, with the few non-zero defaults
    xor eax, eax
    mov ecx, Opts_size/8
    rep stosq
    mov [r14+O_argv], rbx
    mov [r14+O_argc], r12d
    mov [r14+O_rest], r12d            ; rest = argc until `run` finds its file
    mov dword [r14+O_opt], 2
    lea rdi, [r14+O_tmp_exe]
    lea rsi, [tpl_run]
    mov ecx, 3
    rep movsq
    cmp r12d, 3
    jl .usage
    mov r15, [rbx+8]                  ; cmd = argv[1]
    mov rdi, r15
    lea rsi, [s_run]
    ccall strcmp
    test eax, eax
    sete byte [r14+O_is_run]
    mov rdi, r15
    lea rsi, [s_check]
    ccall strcmp
    test eax, eax
    sete byte [r14+O_is_check]
    mov rdi, r15
    lea rsi, [s_build]
    ccall strcmp
    test eax, eax
    je .command_ok
    cmp byte [r14+O_is_run], 0
    jne .command_ok
    cmp byte [r14+O_is_check], 0
    jne .command_ok
.usage:
    call usage
.command_ok:
    mov r13d, 2
.arg_loop:
    cmp r13d, r12d
    jge .args_done
    mov r15, [rbx+r13*8]
    OPT_VALUE s_o, .not_o             ; -o OUT
    mov [r14+O_out], rax
    jmp .next
.not_o:
    OPT_VALUE s_emit_c, .not_emit     ; --emit-c PATH
    mov [r14+O_emit], rax
    jmp .next
.not_emit:
    OPT_VALUE s_backend, .not_backend ; --backend c | native
    mov r15, rax
    mov rdi, r15
    lea rsi, [s_native]
    ccall strcmp
    test eax, eax
    jne .not_native
    mov byte [r14+O_native], 1
    jmp .next
.not_native:
    mov rdi, r15
    lea rsi, [s_c]
    ccall strcmp
    test eax, eax
    jne .usage
    mov byte [r14+O_native], 0
    jmp .next
.not_backend:
    OPT_VALUE s_opt, .not_opt         ; --opt N
    mov rdi, rax
    ccall atoi
    mov [r14+O_opt], eax
    jmp .next
.not_opt:
    OPT_FLAG s_quiet, [quiet_warnings]
    OPT_VALUE s_color, .not_color     ; --color always | never | auto
    mov r15, rax
    mov rdi, r15
    lea rsi, [s_always]
    ccall strcmp
    test eax, eax
    jne .not_always
    mov dword [message_color], 1
    jmp .next
.not_always:
    mov rdi, r15
    lea rsi, [s_never]
    ccall strcmp
    test eax, eax
    jne .not_never
    mov dword [message_color], 2
    jmp .next
.not_never:
    mov rdi, r15
    lea rsi, [s_auto]
    ccall strcmp
    test eax, eax
    jne .bad_color
    mov dword [message_color], 0
    jmp .next
.bad_color:
    lea rdi, [m_color]
    mov rsi, r15
    xor eax, eax
    call fatal
.not_color:
    OPT_VALUE s_messages, .not_messages ; --messages json | text
    mov r15, rax
    mov rdi, r15
    lea rsi, [s_json]
    ccall strcmp
    test eax, eax
    jne .not_json
    mov byte [message_json], 1
    jmp .next
.not_json:
    mov rdi, r15
    lea rsi, [s_text]
    ccall strcmp
    test eax, eax
    jne .bad_messages
    mov byte [message_json], 0
    jmp .next
.bad_messages:
    lea rdi, [m_messages]
    mov rsi, r15
    xor eax, eax
    call fatal
.not_messages:
    OPT_FLAG s_explain, [r14+O_explain]
    OPT_FLAG s_strict, [opt_strict]
    OPT_FLAG s_checked, [opt_checked]
    OPT_FLAG s_leak_check, [opt_leak_check]
    OPT_FLAG s_no_prove, [opt_no_prove]
    cmp qword [r14+O_file], 0         ; the first other argument is the file
    jne .usage
    mov [r14+O_file], r15
    cmp byte [r14+O_is_run], 0        ; `run FILE ARGS...`: the rest belongs to the program
    je .next
    lea eax, [r13+1]
    mov [r14+O_rest], eax
    jmp .args_done
.next:
    inc r13d
    jmp .arg_loop
.args_done:
    cmp qword [r14+O_file], 0
    je .usage

    ; where the standard library and the run-time header live: next to the compiler
    lea rdi, [s_proc_self_exe]
    mov rsi, rsp
    mov edx, 4095
    ccall readlink
    test rax, rax
    jns .have_exe
    lea rdi, [m_no_install]
    xor eax, eax
    call fatal
.have_exe:
    mov byte [rsp+rax], 0
    mov rdi, rsp                      ; exe_dir = dirname(copy of exe)
    mov rsi, rax
    call xstrndup
    mov rdi, rax
    ccall dirname
    mov [r14+O_exe_dir], rax
    mov rdi, rsp                      ; root = dirname(dirname(exe))
    ccall dirname
    mov rdi, rax
    ccall dirname
    mov r15, rax
    lea rdi, [s_env_lib]              ; lib_dir = $CSAFE_LIB or <root>/lib
    ccall getenv
    test rax, rax
    jne .have_lib
    lea rdi, [f_lib]
    mov rsi, r15
    xor eax, eax
    call xfmt
.have_lib:
    mov [lib_dir], rax
    lea rdi, [s_env_runtime]          ; rt_dir = $CSAFE_RUNTIME or <root>/runtime
    ccall getenv
    test rax, rax
    jne .have_runtime
    lea rdi, [f_runtime]
    mov rsi, r15
    xor eax, eax
    call xfmt
.have_runtime:
    mov [r14+O_rt_dir], rax
    cmp byte [r14+O_native], 0
    je .compile
    cmp byte [opt_leak_check], 0
    je .compile
    lea rdi, [m_leak_native]
    xor eax, eax
    call fatal
.compile:
    mov rdi, [r14+O_file]
    call check_program
    call prove_program
    call show_warnings
    cmp byte [r14+O_explain], 0
    je .checked_only
    call prove_report
    mov rdi, [stdout]
    ccall fflush
.checked_only:
    xor eax, eax
    cmp byte [r14+O_is_check], 0      ; `check` without --emit-c builds nothing
    je .build
    cmp qword [r14+O_emit], 0
    je .out
.build:
    mov rdi, r14
    cmp byte [r14+O_native], 0
    jne .native
    call build_c
    jmp .out
.native:
    call build_native
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

section .note.GNU-stack noexec
