; Macros and local layouts for main.asm.

; VEC(T) { T *data; int len; int cap; }
%define Vec_data 0
%define Vec_len  8
%define Vec_cap  12

; The options and state of one run of the `csafe` command (a stack structure of main;
; the C version has these as local variables).
%define O_file     0                ; const char *file: the program to compile
%define O_out      8                ; const char *out: the executable's path (-o), or NULL
%define O_emit     16               ; const char *emit_path: --emit-c, or NULL
%define O_argv     24               ; char **argv
%define O_exe_dir  32               ; the directory the compiler's executable is in
%define O_rt_dir   40               ; where the run-time header lives
%define O_argc     48               ; int
%define O_rest     52               ; int: index of the first argument for the program (`run`)
%define O_opt      56               ; int: --opt, the C optimization level
%define O_is_run   60               ; bool
%define O_is_check 61               ; bool
%define O_native   62               ; bool: --backend native
%define O_explain  63               ; bool
%define O_tmp_exe  64               ; char[24]: "/tmp/csafe_run_XXXXXX", the template
%define Opts_size  96

; OPT_VALUE flag, label: when the argument in r15 is the option `flag` and one more
; argument follows (r13d = index of this one, r12d = argc), advance r13d to that value
; and fall through with rax = the value; otherwise jump to label.
%macro OPT_VALUE 2
    mov rdi, r15
    lea rsi, [%1]
    ccall strcmp
    test eax, eax
    jne %2
    lea eax, [r13+1]
    cmp eax, r12d
    jge %2
    inc r13d
    mov rax, [rbx+r13*8]
%endmacro

; OPT_FLAG flag, target: when the argument in r15 is the option `flag`, set the byte
; at target to 1 and go on to the next argument (.next).
%macro OPT_FLAG 2
    mov rdi, r15
    lea rsi, [%1]
    ccall strcmp
    test eax, eax
    jne %%no
    mov byte %2, 1
    jmp .next
%%no:
%endmacro
