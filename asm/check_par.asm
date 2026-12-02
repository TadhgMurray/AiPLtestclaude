; check_par.asm: parallel code and what it may touch (replaces src/check_par.c; the
; declarations are in src/check.h).
;
; The body of a `parallel for`, a `parallel { }` block or a `parallel [ ... ]`
; comprehension becomes a *task*: a function that the run-time library calls from several
; threads. What has to be decided while compiling is that no two tasks can touch the same
; place while one of them changes it. That is done in two parts once the whole program has
; been checked:
;
;   1. what each function may change outside its own variables (globals, fields of class
;      instances), followed through every call, so a task cannot reach shared state by
;      calling something (compute_effects);
;   2. how each task uses each outer variable (analyze_region): a pass of a loop may
;      change only the element at its own position, and the statements of a `parallel`
;      block must use different variables.
;
; The file also holds `lock`, the test that contract conditions change nothing, and the
; lowering of `Py.attempt`.

%include "layouts.inc"
%include "macros.inc"
%include "check_par_macros.inc"

default rel
bits 64

extern xalloc, xgrow, xfmt, intern, error_at
extern memcpy, strcmp
extern next_id, ce_new, ce_var, ce_int, ce_bool, ce_intr, ce_bin, ce_cmp, ce_and, ce_index
extern ce_block, ce_copy, check_expr, coerce, read_var, require_writable
extern cs_new, cs_let, cs_expr, cs_assign, emit, new_tmp, push_scope, pop_scope
extern declare_local, lookup_local, check_stmt, ctx_init, da_assign, bind_pattern
extern new_lambda_func, mod_lookup_own, capture_by_ref, comp_body
extern type_list, type_opt, type_func, type_nominal, type_info, type_str
extern type_is_number, type_is_float, type_is_signed, type_bits
extern all_funcs, init_func, error_count, prelude, program_uses_python
extern t_error, t_void, t_bool, t_int, t_string

global program_uses_threads, effects_known
global check_parallel_for, check_parallel_block, check_parallel_comp, check_lock
global py_attempt, note_contract_cond, check_parallel_regions

%ifdef DEV
global regions, edges, accs, conds, cond_locals, cond_kind, cond_bad, cur, reg, cur_task
%endif

section .bss
align 8
regions:        resq 2              ; VEC(Region): the parallel regions found so far
edges:          resq 2              ; VEC(Edge): calls that pass effects on
accs:           resq 2              ; VEC(Access): the uses found in the region being analysed
conds:          resq 2              ; VEC(Cond): the contract conditions noted
cond_locals:    resq 2              ; VarVec: variables a condition makes for itself
cond_kind:      resq 1              ; const char *: "requires", "assert", ...
cur:            resq 1              ; Func *: the function whose effects are being collected
reg:            resq 1              ; Region *: the region being analysed
cur_task:       resd 1              ; int: the task of it being looked at
cond_bad:       resb 1              ; bool: this condition has been reported already
program_uses_threads: resb 1        ; bool: has parallel code, a Mutex or an Atomic
effects_known:  resb 1              ; bool: every function's `effects` has been worked out

section .text

; ---------------------------------------------------------------------------
; Vectors. A VEC(T) is { T *data; int len; int cap; }; growing follows util.h's vec_push
; (capacity 8, then doubling, grown with xgrow).
; ---------------------------------------------------------------------------

; void *vec_slot(Vec *v, size_t esize)
;   Makes room for one more element and returns its address.
;   rbx = v, r12 = element size, r13d = new capacity
FUNC vec_slot
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov eax, [rbx + VEC_len]
    cmp eax, [rbx + VEC_cap]
    jne .room
    mov r13d, [rbx + VEC_cap]
    add r13d, r13d                  ; ncap = cap ? cap * 2 : 8
    jnz .grow
    mov r13d, 8
.grow:
    mov rdi, [rbx + VEC_data]
    movsxd rsi, dword [rbx + VEC_cap]
    imul rsi, r12
    movsxd rdx, r13d
    imul rdx, r12
    call xgrow
    mov [rbx + VEC_data], rax
    mov [rbx + VEC_cap], r13d
.room:
    movsxd rax, dword [rbx + VEC_len]
    inc dword [rbx + VEC_len]
    imul rax, r12
    add rax, [rbx + VEC_data]
    pop r13
    pop r12
    pop rbx
    ret

; void vec_push8(Vec *v, void *x)       push a pointer.   rdi = v, rsi = x
FUNC vec_push8
    push rbx
    mov rbx, rsi
    mov esi, 8
    call vec_slot
    mov [rax], rbx
    pop rbx
    ret

; void vec_push_n(Vec *v, const void *elem, size_t size)    push a copy of a structure
;   rdi = v, rsi = elem, rdx = size
FUNC vec_push_n
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rsi
    mov r12, rdx
    mov rsi, rdx
    call vec_slot
    mov rdi, rax
    mov rsi, rbx
    mov rdx, r12
    ccall memcpy
    add rsp, 8
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; What functions change
; ---------------------------------------------------------------------------

; static void eff_note(Func *f, int bit, Loc loc, const char *what)
;   rdi = f, esi = bit, rdx:rcx = loc (first eight bytes, last four), r8 = what
;   Records that f has this kind of effect. The description kept is of a change to a
;   global or an object if there is one, else of the first effect.
FUNC eff_note
    mov eax, [rdi + Func.effects]
    test eax, esi
    jnz .ret                        ; already known
    test eax, eax
    jz .set                         ; the first effect
    cmp esi, EFF_IO
    je .keep                        ; an I/O effect never replaces what is there
    test eax, EFF_GLOBAL | EFF_HEAP
    jnz .keep                       ; a change to a global or an object stays
.set:
    mov [rdi + Func.eff_loc], rdx
    mov [rdi + Func.eff_loc + 8], ecx
    mov [rdi + Func.eff_what], r8
.keep:
    or [rdi + Func.effects], esi
.ret:
    ret

; The ops that print, read, wait, ... : { int op; const char *text } pairs, ended by -1.
section .rodata
align 8
io_table:
    dq I_PRINT, io_prints
    dq I_WRITE, io_prints
    dq I_READ_LINE, io_reads
    dq I_EXIT, io_exits
    dq I_WRITE_FILE, io_file
    dq I_APPEND_FILE, io_file
    dq I_REMOVE_FILE, io_file
    dq I_SLEEP, io_waits
    dq I_RANDOM, io_random
    dq I_SEED, io_random
    dq I_CLOCK, io_clock
    dq I_NOW, io_clock
    dq I_FOREIGN, io_foreign
    dq I_PY_IMPORT, io_python
    dq I_PY_GETATTR, io_python
    dq I_PY_SETATTR, io_python
    dq I_PY_CALL, io_python
    dq I_PY_GETITEM, io_python
    dq I_PY_SETITEM, io_python
    dq I_PY_BINOP, io_python
    dq I_PY_CMP, io_python
    dq I_PY_LEN, io_python
    dq I_PY_ITER, io_python
    dq I_PY_NEXT, io_python
    dq I_PY_ATTEMPT, io_python
    dq -1, 0
io_prints:  db "prints", 0
io_reads:   db "reads input", 0
io_exits:   db "ends the program", 0
io_file:    db "changes a file", 0
io_waits:   db "waits", 0
io_random:  db "uses random numbers", 0
io_clock:   db "reads the clock", 0
io_foreign: db "calls foreign code", 0
io_python:  db "runs Python code", 0

; The ops that change the list, map or set they are given as first argument.
writes_table:
    dd I_LIST_PUSH, I_LIST_POP, I_LIST_INSERT, I_LIST_REMOVE_AT, I_LIST_CLEAR, I_LIST_EXTEND
    dd I_MAP_SET, I_MAP_REMOVE, I_MAP_CLEAR, I_SET_ADD
    dd -1
section .text

; static const char *intr_io(int op)       edi = op
;   How the intrinsic touches the outside world, or NULL (reading files, the
;   environment and the arguments only looks; starting tasks is not a change either).
FUNC intr_io
    lea rax, [io_table]
.next:
    mov rcx, [rax]
    cmp rcx, -1
    je .none
    cmp ecx, edi
    je .found
    add rax, 16
    jmp .next
.found:
    mov rax, [rax + 8]
    ret
.none:
    xor eax, eax
    ret

; static bool intr_writes(int op)          edi = op
;   Does the intrinsic change its first argument (a list, map or set)?
FUNC intr_writes
    lea rax, [writes_table]
.next:
    mov ecx, [rax]
    cmp ecx, -1
    je .no
    cmp ecx, edi
    je .yes
    add rax, 4
    jmp .next
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static bool call_writes_arg(CExpr *e, int i)      rdi = e, esi = i
;   Does the call change its i-th argument: a `ref` argument, or the struct a method that
;   changes `this` is called on?
FUNC call_writes_arg
    mov rax, [rdi + CExpr.refs]
    test rax, rax
    jz .method
    movsxd rcx, esi
    cmp byte [rax + rcx], 0
    jne .yes
.method:
    test esi, esi
    jnz .no
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_CALL
    je .kind_ok
    cmp eax, CE_CALL_VIRT
    jne .no
.kind_ok:
    mov rax, [rdi + CExpr.fn]
    test rax, rax
    jz .no
    cmp byte [rax + Func.is_method], 0
    je .no
    cmp byte [rax + Func.is_ctor], 0
    jne .no
    mov rcx, [rax + Func.owner]
    test rcx, rcx
    jz .no
    cmp dword [rcx + Type.kind], TY_STRUCT
    jne .no
    cmp byte [rax + Func.mutates_this], 0
    jne .yes
.no:
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret

; static void eff_write(CExpr *p)            rdi = p
;   Changing this place: does it change a global, or an object that others may hold?
;   rbx = the whole place (for its location), r12 = the part being looked at
FUNC eff_write
    FENTER 0
    mov rbx, rdi
    mov r12, rdi
.loop:
    mov eax, [r12 + CExpr.kind]
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_INDEX
    je .step
    cmp eax, CE_MAP_GET
    je .step
    cmp eax, CE_TUPLE_GET
    je .step
    cmp eax, CE_OPT_GET
    je .step
    cmp eax, CE_ENUM_GET
    je .step
    jmp .done
.step:
    mov r12, [r12 + CExpr.a]
    jmp .loop
.var:
    mov rax, [r12 + CExpr.var]
    cmp byte [rax + CVar.is_global], 0
    je .done
    STR rdi, "changes the global variable `%s`"
    mov rsi, [rax + CVar.name]
    xor eax, eax
    call xfmt
    mov r8, rax
    mov rdi, [cur]
    mov esi, EFF_GLOBAL
    LOCLD rdx, ecx, rbx + CExpr.loc
    call eff_note
    jmp .done
.field:
    mov rax, [r12 + CExpr.a]
    mov rcx, [rax + CExpr.type]
    cmp dword [rcx + Type.kind], TY_CLASS
    jne .step                       ; a field of a struct is part of the struct
    mov rdx, [cur]
    cmp byte [rdx + Func.is_ctor], 0
    je .shared
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .shared
    mov rsi, [rax + CExpr.var]
    cmp rsi, [rdx + Func.this_var]
    je .done                        ; a constructor building its own object
.shared:
    mov rdi, rcx
    call type_info
    movsxd rcx, dword [r12 + CExpr.index]
    imul rcx, rcx, Field_size
    add rcx, [rax + TypeInfo.fields]
    mov r13, [rcx + Field.name]
    mov rax, [r12 + CExpr.a]
    mov rdi, [rax + CExpr.type]
    call type_str
    STR rdi, "changes the field `%s` of a `%s`, which other code may share"
    mov rsi, r13
    mov rdx, rax
    xor eax, eax
    call xfmt
    mov r8, rax
    mov rdi, [cur]
    mov esi, EFF_HEAP
    LOCLD rdx, ecx, rbx + CExpr.loc
    call eff_note
.done:
    FLEAVE

; static void edge_direct(Edge *ed, CExpr *e)       rdi = ed, rsi = e
;   Edge ed = { cur, e->fn, 0, NULL, NULL, e->loc }
FUNC edge_direct
    mov rax, [cur]
    mov [rdi + Edge.from], rax
    mov rax, [rsi + CExpr.fn]
    mov [rdi + Edge.to], rax
    mov dword [rdi + Edge.kind], 0
    mov qword [rdi + Edge.name], 0
    mov qword [rdi + Edge.ftype], 0
    mov rax, [rsi + CExpr.loc]
    mov [rdi + Edge.loc], rax
    mov eax, [rsi + CExpr.loc + 8]
    mov [rdi + Edge.loc + 8], eax
    ret

; static void eff_expr(CExpr *e)             rdi = e
;   Notes what the expression's own operations change, and the calls it makes.
;   rbx = e, r12d = argument index; an Edge is built at [rsp]
FUNC eff_expr
    test rdi, rdi
    jz .nil
    FENTER Edge_size
    mov rbx, rdi
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_INTR
    je .intr
    JCALL eax, .call
    cmp eax, CE_CLOSURE
    je .closure
    cmp eax, CE_FUNCREF
    je .funcref
    cmp eax, CE_BLOCK
    je .block
    jmp .rec
.intr:
    mov edi, [rbx + CExpr.op]
    call intr_writes
    test al, al
    jz .stream
    cmp dword [rbx + CExpr.nargs], 0
    je .stream
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax]
    call eff_write
.stream:
    cmp dword [rbx + CExpr.op], I_STREAM_NEXT
    jne .io
    mov rax, [rbx + CExpr.args]
    mov rax, [rax]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .shared_stream
    mov rax, [rax + CExpr.var]
    cmp byte [rax + CVar.fresh_stream], 0
    jne .io                         ; a stream made right here
.shared_stream:
    mov rdi, [cur]
    mov esi, EFF_HEAP
    LOCLD rdx, ecx, rbx + CExpr.loc
    STR r8, "takes a value from a stream that other code may share"
    call eff_note
.io:
    mov edi, [rbx + CExpr.op]
    call intr_io
    test rax, rax
    jz .rec
    mov r8, rax
    mov rdi, [cur]
    mov esi, EFF_IO
    LOCLD rdx, ecx, rbx + CExpr.loc
    call eff_note
    jmp .rec
.call:
    xor r12d, r12d
.args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .edge
    mov rdi, rbx
    mov esi, r12d
    call call_writes_arg
    test al, al
    jz .args_next
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call eff_write
.args_next:
    inc r12d
    jmp .args
.edge:
    mov rdi, rsp
    mov rsi, rbx
    call edge_direct
    cmp dword [rbx + CExpr.kind], CE_CALL_VIRT
    jne .not_virt
    mov dword [rsp + Edge.kind], 1
.not_virt:
    cmp dword [rbx + CExpr.kind], CE_CALL_IFACE
    jne .not_iface
    mov dword [rsp + Edge.kind], 2  ; by method name
    mov qword [rsp + Edge.to], 0
    mov rdi, [rbx + CExpr.type2]
    call type_info
    movsxd rcx, dword [rbx + CExpr.index]
    imul rcx, rcx, Method_size
    add rcx, [rax + TypeInfo.methods]
    mov rcx, [rcx + Method.name]
    mov [rsp + Edge.name], rcx
.not_iface:
    cmp dword [rbx + CExpr.kind], CE_CALL_CLOSURE
    jne .push_edge
    mov dword [rsp + Edge.kind], 3  ; by function type
    mov qword [rsp + Edge.to], 0
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.type]
    mov [rsp + Edge.ftype], rax
.push_edge:
    lea rdi, [edges]
    mov rsi, rsp
    mov edx, Edge_size
    call vec_push_n
    jmp .rec
.closure:
    mov rax, [rbx + CExpr.fn]
    cmp byte [rax + Func.is_task], 0
    jne .task
    mov byte [rax + Func.address_taken], 1
    jmp .rec
.task:                              ; a task started here runs here
    mov rdi, rsp
    mov rsi, rbx
    call edge_direct
    lea rdi, [edges]
    mov rsi, rsp
    mov edx, Edge_size
    call vec_push_n
    jmp .rec
.funcref:
    mov rax, [rbx + CExpr.fn]
    mov byte [rax + Func.address_taken], 1
    jmp .rec
.block:
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    call eff_stmts
.rec:
    mov rdi, [rbx + CExpr.a]
    call eff_expr
    mov rdi, [rbx + CExpr.b]
    call eff_expr
    cmp dword [rbx + CExpr.kind], CE_INDEX
    je .no_c
    mov rdi, [rbx + CExpr.c]
    call eff_expr
.no_c:
    xor r12d, r12d
.rec_args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call eff_expr
    inc r12d
    jmp .rec_args
.done:
    FLEAVE
.nil:
    ret

; static void eff_stmts(CStmt **ss, int n)        rdi = ss, esi = n
;   rbx = ss, r12d = n, r13d = i, r14 = the statement
FUNC eff_stmts
    FENTER 0
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.loop:
    cmp r13d, r12d
    jge .done
    mov r14, [rbx + r13*8]
    cmp dword [r14 + CStmt.kind], CS_ASSIGN
    jne .not_assign
    mov rdi, [r14 + CStmt.target]
    call eff_write
.not_assign:
    mov rdi, [r14 + CStmt.e]
    call eff_expr
    mov rdi, [r14 + CStmt.target]
    call eff_expr
    mov rdi, [r14 + CStmt.msg]
    call eff_expr
    mov rdi, [r14 + CStmt.body]
    mov esi, [r14 + CStmt.nbody]
    call eff_stmts
    mov rdi, [r14 + CStmt.els]
    mov esi, [r14 + CStmt.nels]
    call eff_stmts
    mov rdi, [r14 + CStmt.step]
    mov esi, [r14 + CStmt.nstep]
    call eff_stmts
    inc r13d
    jmp .loop
.done:
    FLEAVE

; static bool overrides(Func *g, Func *base)      rdi = g, rsi = base
;   Is `base` g or something g overrides?
FUNC overrides
.loop:
    test rdi, rdi
    jz .no
    cmp rdi, rsi
    je .yes
    mov rdi, [rdi + Func.overridden]
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static bool eff_flow(Func *from, Func *to, Loc loc)
;   rdi = from, rsi = to, rdx:rcx = loc
;   from takes over the effects of to that it does not have yet; true if there were any.
;   rbx = from, r12 = to, r13:r14d = loc, r15d = from's effects before; [rsp] = what is added
FUNC eff_flow
    FENTER 16
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14d, ecx
    mov r15d, [rbx + Func.effects]
    mov eax, r15d
    not eax
    and eax, [r12 + Func.effects]   ; add = to->effects & ~from->effects
    jz .no
    cmp r12, rbx
    je .no
    mov [rsp], eax
    test r15d, r15d
    jnz .merge
    mov [rbx + Func.eff_loc], r13
    mov [rbx + Func.eff_loc + 8], r14d
    cmp byte [r12 + Func.is_task], 0
    je .not_task
    STR rsi, "a parallel task"
    jmp .named
.not_task:
    cmp byte [r12 + Func.is_lambda], 0
    je .plain
    STR rsi, "a lambda"
    jmp .named
.plain:
    STR rdi, "`%s`"
    mov rsi, [r12 + Func.name]
    xor eax, eax
    call xfmt
    mov rsi, rax
.named:
    STR rdi, "calls %s, which %s"
    mov rdx, [r12 + Func.eff_what]
    xor eax, eax
    call xfmt
    mov [rbx + Func.eff_what], rax
.merge:
    mov eax, [rsp]
    or [rbx + Func.effects], eax
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    FLEAVE

; static void compute_effects(void)
;   First every function's own effects and the calls it makes, then the effects passed
;   along the calls until nothing changes. A virtual call, a call through an interface
;   and a call of a function value reach every function that could be the target.
;   r12d = loop index, r13d = changed, r14d = k, r15 = g, rbx = the edge
FUNC compute_effects
    FENTER 0
    xor r12d, r12d
.pass1:                             ; every function, then the global initialiser
    cmp r12d, [all_funcs + VEC_len]
    jg .fix
    jne .from_vec
    mov rbx, [init_func]
    jmp .have
.from_vec:
    mov rax, [all_funcs + VEC_data]
    mov rbx, [rax + r12*8]
.have:
    test rbx, rbx
    jz .pass1_next
    cmp dword [rbx + Func.state], 2
    jne .pass1_next
    mov [cur], rbx
    mov rdi, [rbx + Func.body]
    mov esi, [rbx + Func.nbody]
    call eff_stmts
.pass1_next:
    inc r12d
    jmp .pass1
.fix:
    xor r13d, r13d
    xor r12d, r12d
.edge_loop:
    cmp r12d, [edges + VEC_len]
    jge .edges_done
    movsxd rax, r12d
    imul rax, rax, Edge_size
    add rax, [edges + VEC_data]
    mov rbx, rax
    cmp dword [rbx + Edge.kind], 0
    jne .indirect
    mov rdi, [rbx + Edge.from]
    mov rsi, [rbx + Edge.to]
    LOCLD rdx, ecx, rbx + Edge.loc
    call eff_flow
    movzx eax, al
    or r13d, eax
    jmp .edge_next
.indirect:
    xor r14d, r14d
.func_loop:
    cmp r14d, [all_funcs + VEC_len]
    jge .edge_next
    mov rax, [all_funcs + VEC_data]
    mov r15, [rax + r14*8]
    cmp dword [r15 + Func.state], 2
    jne .func_next
    cmp dword [r15 + Func.effects], 0
    je .func_next
    mov eax, [rbx + Edge.kind]
    cmp eax, 1
    je .by_virtual
    cmp eax, 2
    je .by_name
    cmp byte [r15 + Func.address_taken], 0      ; by function type
    je .func_next
    mov rax, [rbx + Edge.ftype]
    cmp [r15 + Func.ftype], rax
    jne .func_next
    jmp .hit
.by_virtual:
    mov rdi, r15
    mov rsi, [rbx + Edge.to]
    call overrides
    test al, al
    jz .func_next
    jmp .hit
.by_name:
    cmp byte [r15 + Func.is_method], 0
    je .func_next
    mov rax, [r15 + Func.decl]
    test rax, rax
    jz .func_next
    mov rax, [rax + FuncDecl.name]
    cmp rax, [rbx + Edge.name]
    jne .func_next
.hit:
    mov rdi, [rbx + Edge.from]
    mov rsi, r15
    LOCLD rdx, ecx, rbx + Edge.loc
    call eff_flow
    movzx eax, al
    or r13d, eax
.func_next:
    inc r14d
    jmp .func_loop
.edge_next:
    inc r12d
    jmp .edge_loop
.edges_done:
    test r13d, r13d
    jnz .fix
    FLEAVE

; ---------------------------------------------------------------------------
; How tasks use outer variables
; ---------------------------------------------------------------------------

; static bool is_dvar(CVar *v)               rdi = v
;   Does v hold a different value in every pass of the loop being analysed?
FUNC is_dvar
    mov rax, [reg]
    mov ecx, [rax + Region.ndvars]
    xor edx, edx
.loop:
    cmp edx, ecx
    jge .no
    cmp [rax + Region.dvars + rdx*8], rdi
    je .yes
    inc edx
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static bool core_same(CExpr *a, CExpr *b)       rdi = a, rsi = b
;   The same number, variable or sum/difference/product of those?
FUNC core_same
    test rdi, rdi
    jz .null
    test rsi, rsi
    jz .null
    mov eax, [rdi + CExpr.kind]
    cmp eax, [rsi + CExpr.kind]
    jne .no
    cmp eax, CE_INT
    je .int
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_BINOP
    je .binop
.no:
    xor eax, eax
    ret
.null:                              ; both NULL
    cmp rdi, rsi
    sete al
    movzx eax, al
    ret
.int:
    mov rax, [rdi + CExpr.ival]
    cmp rax, [rsi + CExpr.ival]
    sete al
    movzx eax, al
    ret
.var:
    mov rax, [rdi + CExpr.var]
    cmp rax, [rsi + CExpr.var]
    sete al
    movzx eax, al
    ret
.binop:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov eax, [rbx + CExpr.op]
    cmp eax, [r12 + CExpr.op]
    jne .binop_no
    mov rdi, [rbx + CExpr.a]
    mov rsi, [r12 + CExpr.a]
    call core_same
    test al, al
    jz .binop_no
    mov rdi, [rbx + CExpr.b]
    mov rsi, [r12 + CExpr.b]
    call core_same
    jmp .binop_out
.binop_no:
    xor eax, eax
.binop_out:
    pop r13
    pop r12
    pop rbx
    ret

; static bool is_invariant(CExpr *e)         rdi = e
;   Is e the same in every pass and free of effects? Only then can it be the width of a
;   stripe: a number, a variable the task captured, or sums, differences and products.
FUNC is_invariant
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_INT
    je .yes
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_BINOP
    je .binop
.no:
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret
.var:                               ; a capture of the task (checked again once writes are known)
    mov rcx, [rdi + CExpr.var]
    mov rax, [reg]
    movsxd rdx, dword [cur_task]
    mov rax, [rax + Region.tasks]
    mov rax, [rax + rdx*8]
    mov rsi, [rax + Func.captures]
    mov edx, [rax + Func.ncaptures]
    xor eax, eax
.cap:
    cmp eax, edx
    jge .no
    cmp [rsi + rax*8], rcx
    je .yes
    inc eax
    jmp .cap
.binop:
    mov eax, [rdi + CExpr.op]
    cmp eax, OP_ADD
    je .both
    cmp eax, OP_SUB
    je .both
    cmp eax, OP_MUL
    jne .no
.both:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov rdi, [rbx + CExpr.a]
    call is_invariant
    test al, al
    jz .both_out
    mov rdi, [rbx + CExpr.b]
    call is_invariant
.both_out:
    pop r13
    pop r12
    pop rbx
    ret

; static bool mul_of_dvar(CExpr *m, CVar **d, CExpr **w)     rdi = m, rsi = d, rdx = w
;   Is m `i * width` or `width * i`, with i a variable that differs between passes and
;   the width the same in every pass? Gives i in *d and the width in *w.
;   rbx = m, r12 = d, r13 = w
FUNC mul_of_dvar
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    cmp dword [rbx + CExpr.kind], CE_BINOP
    jne .no
    cmp dword [rbx + CExpr.op], OP_MUL
    jne .no
    mov rax, [rbx + CExpr.a]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .second
    mov rdi, [rax + CExpr.var]
    call is_dvar
    test al, al
    jz .second
    mov rdi, [rbx + CExpr.b]
    call is_invariant
    test al, al
    jz .second
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.var]
    mov [r12], rax
    mov rax, [rbx + CExpr.b]
    mov [r13], rax
    jmp .yes
.second:
    mov rax, [rbx + CExpr.b]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .no
    mov rdi, [rax + CExpr.var]
    call is_dvar
    test al, al
    jz .no
    mov rdi, [rbx + CExpr.a]
    call is_invariant
    test al, al
    jz .no
    mov rax, [rbx + CExpr.b]
    mov rax, [rax + CExpr.var]
    mov [r12], rax
    mov rax, [rbx + CExpr.a]
    mov [r13], rax
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    FLEAVE

; static void own_index(CExpr *ix, Access *a)       rdi = ix, rsi = a
;   Is the index this pass's own: `i`, `i * w + k` or `k + i * w`? Then a->own is i and
;   a->width the width (NULL for `i` alone).
;   rbx = ix, r12 = a, r13 = the index expression
FUNC own_index
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    cmp dword [rbx + CExpr.index2], 0
    jne .done                       ; counted from the end
    mov r13, [rbx + CExpr.b]
    cmp dword [r13 + CExpr.kind], CE_VAR
    jne .sum
    mov rdi, [r13 + CExpr.var]
    call is_dvar
    test al, al
    jz .sum
    mov rax, [r13 + CExpr.var]
    mov [r12 + Access.own], rax
    jmp .done
.sum:
    cmp dword [r13 + CExpr.kind], CE_BINOP
    jne .done
    cmp dword [r13 + CExpr.op], OP_ADD
    jne .done
    mov rdi, [r13 + CExpr.a]
    lea rsi, [r12 + Access.own]
    lea rdx, [r12 + Access.width]
    call mul_of_dvar
    test al, al
    jnz .done
    mov rdi, [r13 + CExpr.b]
    lea rsi, [r12 + Access.own]
    lea rdx, [r12 + Access.width]
    call mul_of_dvar
.done:
    FLEAVE

; static bool is_static_step(CExpr *s)         rdi = s
;   A step into a part of the variable that is fixed: a field of a struct, a tuple
;   part, the value of an optional, a case's field.
FUNC is_static_step
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_TUPLE_GET
    je .yes
    cmp eax, CE_OPT_GET
    je .yes
    cmp eax, CE_ENUM_GET
    je .yes
    xor eax, eax
    ret
.field:
    mov rax, [rdi + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_CLASS
    setne al
    movzx eax, al
    ret
.yes:
    mov eax, 1
    ret

; static bool is_path_kind(CExpr *e)          rdi = e
FUNC is_path_kind
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_VAR
    je .yes
    cmp eax, CE_FIELD
    je .yes
    cmp eax, CE_TUPLE_GET
    je .yes
    cmp eax, CE_INDEX
    je .yes
    cmp eax, CE_OPT_GET
    je .yes
    cmp eax, CE_MAP_GET
    je .yes
    cmp eax, CE_ENUM_GET
    je .yes
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret

; static void an_path(CExpr *p, int kind)        rdi = p, esi = kind
;   p is a place (a variable with fields, indexes, ... after it) that a task uses: kind 0
;   reads it, 1 changes it, 2 asks its length. If the variable is one the task reaches in
;   place, an Access is recorded.
;   rbx = p, r12d = kind, r13 = q (the variable at the bottom), r14d = n (steps found)
;   [rsp + A_] = the Access, [rsp + CHAIN] = the steps from the outside inward
%define AN_A        0
%define AN_CHAIN    Access_size
FUNC an_path
    FENTER Access_size + MAXSTEPS*8
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdi
    xor r14d, r14d
.chain:
    cmp r14d, MAXSTEPS
    jge .chain_done
    mov eax, [r13 + CExpr.kind]
    cmp eax, CE_FIELD
    je .link
    cmp eax, CE_TUPLE_GET
    je .link
    cmp eax, CE_INDEX
    je .link
    cmp eax, CE_OPT_GET
    je .link
    cmp eax, CE_MAP_GET
    je .link
    cmp eax, CE_ENUM_GET
    jne .chain_done
.link:
    movsxd rax, r14d
    mov [rsp + AN_CHAIN + rax*8], r13
    inc r14d
    mov r13, [r13 + CExpr.a]
    jmp .chain
.chain_done:
    xor r15d, r15d                  ; the indexes and keys are uses of their own
.idx:
    cmp r15d, r14d
    jge .idx_done
    mov rax, [rsp + AN_CHAIN + r15*8]
    cmp dword [rax + CExpr.kind], CE_INDEX
    je .idx_use
    cmp dword [rax + CExpr.kind], CE_MAP_GET
    jne .idx_next
.idx_use:
    mov rdi, [rax + CExpr.b]
    call an_expr
.idx_next:
    inc r15d
    jmp .idx
.idx_done:
    cmp dword [r13 + CExpr.kind], CE_VAR
    je .is_var
    mov rdi, r13
    call an_expr
    jmp .done
.is_var:
    mov rcx, [r13 + CExpr.var]      ; ci = the capture of the task that is this variable
    mov rax, [reg]
    movsxd rdx, dword [cur_task]
    mov rax, [rax + Region.tasks]
    mov rax, [rax + rdx*8]          ; t = reg->tasks[cur_task]
    mov rsi, [rax + Func.captures]
    mov edx, [rax + Func.ncaptures]
    mov r8d, -1
    xor eax, eax
.ci:
    cmp eax, edx
    jge .ci_done
    cmp [rsi + rax*8], rcx
    jne .ci_next
    cmp byte [rcx + CVar.is_ref], 0
    je .ci_next
    mov r8d, eax
.ci_next:
    inc eax
    jmp .ci
.ci_done:
    test r8d, r8d
    js .done
    mov rax, [reg]
    movsxd rdx, dword [cur_task]
    mov rax, [rax + Region.closures]
    mov rax, [rax + rdx*8]          ; clo = reg->closures[cur_task]
    mov rax, [rax + CExpr.args]
    movsxd r8, r8d
    mov rax, [rax + r8*8]           ; clo->args[ci]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .done
    mov r15, [rax + CExpr.var]      ; the outer variable
    mov r8, [r13 + CExpr.var]       ; the task's own handle on it
    lea rdi, [rsp + AN_A]           ; Access a = {0}
    xor eax, eax
    mov ecx, Access_size / 8
    rep stosq
    mov [rsp + Access.inner], r8
    mov [rsp + Access.outer], r15
    mov eax, [cur_task]
    mov [rsp + Access.task], eax
    mov [rsp + Access.kind], r12d
    mov rax, [rbx + CExpr.loc]
    mov [rsp + Access.loc], rax
    mov eax, [rbx + CExpr.loc + 8]
    mov [rsp + Access.loc + 8], eax
    mov r15d, r14d                  ; the steps, from the variable outward
.steps:
    dec r15d
    js .steps_done
    mov rax, [rsp + AN_CHAIN + r15*8]
    cmp dword [rax + CExpr.kind], CE_FIELD
    jne .step_add
    mov rcx, [rax + CExpr.a]
    mov rcx, [rcx + CExpr.type]
    cmp dword [rcx + Type.kind], TY_CLASS
    jne .step_add
    mov dword [rsp + Access.kind], 0        ; from here on it is another object
    jmp .steps_done
.step_add:
    movsxd rcx, dword [rsp + Access.nsteps]
    mov [rsp + Access.steps + rcx*8], rax
    inc dword [rsp + Access.nsteps]
    jmp .steps
.steps_done:
.static:
    mov eax, [rsp + Access.nstatic]
    cmp eax, [rsp + Access.nsteps]
    jge .static_done
    mov rdi, [rsp + Access.steps + rax*8]
    call is_static_step
    test al, al
    jz .static_done
    inc dword [rsp + Access.nstatic]
    jmp .static
.static_done:
    mov rax, [reg]
    cmp byte [rax + Region.is_loop], 0
    je .no_own
    mov eax, [rsp + Access.nstatic]
    cmp eax, [rsp + Access.nsteps]
    jge .no_own
    mov rdi, [rsp + Access.steps + rax*8]
    cmp dword [rdi + CExpr.kind], CE_INDEX
    jne .no_own
    mov rax, [rdi + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_LIST
    jne .no_own
    lea rsi, [rsp + AN_A]
    call own_index
.no_own:
    cmp dword [rsp + Access.kind], 1
    jne .record
    mov rax, [rsp + Access.inner]
    mov byte [rax + CVar.par_written], 1
.record:
    lea rdi, [accs]
    lea rsi, [rsp + AN_A]
    mov edx, Access_size
    call vec_push_n
.done:
    FLEAVE

; static void an_expr(CExpr *e)               rdi = e
;   Finds the uses of outer variables in an expression. rbx = e, r12d = i, r13 = argument
FUNC an_expr
    test rdi, rdi
    jz .nil
    FENTER 0
    mov rbx, rdi
    call is_path_kind
    test al, al
    jz .not_path
    mov rdi, rbx
    xor esi, esi
    call an_path
    jmp .done
.not_path:
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_INTR
    je .intr
    JCALL eax, .call
    cmp eax, CE_CLOSURE
    je .closure
    cmp eax, CE_BLOCK
    je .block
    jmp .plain
.intr:
    xor r12d, r12d
.intr_loop:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov r13, [rax + r12*8]
    test r12d, r12d
    jnz .intr_other
    mov edi, [rbx + CExpr.op]
    call intr_writes
    test al, al
    jz .intr_len
    mov rdi, r13
    mov esi, 1
    call an_path
    jmp .intr_next
.intr_len:
    cmp dword [rbx + CExpr.op], I_LEN
    jne .intr_other
    mov rdi, r13
    call is_path_kind
    test al, al
    jz .intr_other
    mov rdi, r13
    mov esi, 2
    call an_path
    jmp .intr_next
.intr_other:
    mov rdi, r13
    call an_expr
.intr_next:
    inc r12d
    jmp .intr_loop
.call:
    mov rdi, [rbx + CExpr.a]
    call an_expr
    xor r12d, r12d
.call_loop:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov r13, [rax + r12*8]
    mov rdi, rbx
    mov esi, r12d
    call call_writes_arg
    test al, al
    jz .call_other
    mov rdi, r13
    call is_path_kind
    test al, al
    jz .call_other
    mov rdi, r13
    mov esi, 1
    call an_path
    jmp .call_next
.call_other:
    mov rdi, r13
    call an_expr
.call_next:
    inc r12d
    jmp .call_loop
.closure:                           ; a task started inside this one: what it changes, this one changes
    xor r12d, r12d
.clo_loop:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov r13, [rax + r12*8]
    mov rcx, [rbx + CExpr.refs]
    test rcx, rcx
    jz .clo_other
    cmp byte [rcx + r12], 0
    je .clo_other
    cmp dword [r13 + CExpr.kind], CE_VAR
    jne .clo_other
    mov rax, [rbx + CExpr.fn]
    mov rax, [rax + Func.captures]
    mov rax, [rax + r12*8]
    xor esi, esi
    cmp byte [rax + CVar.par_written], 0
    setne sil
    mov rdi, r13
    call an_path
    jmp .clo_next
.clo_other:
    mov rdi, r13
    call an_expr
.clo_next:
    inc r12d
    jmp .clo_loop
.block:
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    call an_stmts
    mov rdi, [rbx + CExpr.a]
    call an_expr
    jmp .done
.plain:
    mov rdi, [rbx + CExpr.a]
    call an_expr
    mov rdi, [rbx + CExpr.b]
    call an_expr
    mov rdi, [rbx + CExpr.c]
    call an_expr
    xor r12d, r12d
.plain_args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call an_expr
    inc r12d
    jmp .plain_args
.done:
    FLEAVE
.nil:
    ret

; static void an_stmts(CStmt **ss, int n)        rdi = ss, esi = n
;   rbx = ss, r12d = n, r13d = i, r14 = the statement
FUNC an_stmts
    FENTER 0
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.loop:
    cmp r13d, r12d
    jge .done
    mov r14, [rbx + r13*8]
    cmp dword [r14 + CStmt.kind], CS_ASSIGN
    jne .rest
    mov rdi, [r14 + CStmt.target]
    call is_path_kind
    test al, al
    jz .target_expr
    mov rdi, [r14 + CStmt.target]
    mov esi, 1
    call an_path
    jmp .rest
.target_expr:
    mov rdi, [r14 + CStmt.target]
    call an_expr
.rest:
    mov rdi, [r14 + CStmt.e]
    call an_expr
    mov rdi, [r14 + CStmt.msg]
    call an_expr
    mov rdi, [r14 + CStmt.body]
    mov esi, [r14 + CStmt.nbody]
    call an_stmts
    mov rdi, [r14 + CStmt.els]
    mov esi, [r14 + CStmt.nels]
    call an_stmts
    mov rdi, [r14 + CStmt.step]
    mov esi, [r14 + CStmt.nstep]
    call an_stmts
    inc r13d
    jmp .loop
.done:
    FLEAVE

; static bool diverge(Access *a, Access *b)        rdi = a, rsi = b
;   Two uses that go into different fields of the variable cannot meet.
FUNC diverge
    mov ecx, [rdi + Access.nstatic]
    mov eax, [rsi + Access.nstatic]
    cmp ecx, eax
    cmovg ecx, eax                  ; n = the smaller
    xor edx, edx
.loop:
    cmp edx, ecx
    jge .no
    mov r8, [rdi + Access.steps + rdx*8]
    mov r9, [rsi + Access.steps + rdx*8]
    mov eax, [r8 + CExpr.kind]
    cmp eax, [r9 + CExpr.kind]
    jne .no
    cmp eax, CE_FIELD
    je .index
    cmp eax, CE_TUPLE_GET
    je .index
    cmp eax, CE_ENUM_GET
    jne .next
.index:
    mov eax, [r8 + CExpr.index]
    cmp eax, [r9 + CExpr.index]
    jne .yes
.next:
    inc edx
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static bool same_own(Access *a, Access *b)       rdi = a, rsi = b
;   Both go to the element at this pass's own position, in the same part of the variable.
FUNC same_own
    mov rax, [rdi + Access.own]
    test rax, rax
    jz .no
    cmp rax, [rsi + Access.own]
    jne .no
    mov eax, [rdi + Access.nstatic]
    cmp eax, [rsi + Access.nstatic]
    jne .no
    mov rax, rdi
    mov rdi, [rax + Access.width]
    mov rsi, [rsi + Access.width]
    jmp core_same
.no:
    xor eax, eax
    ret

; static bool width_ok(CExpr *w)             rdi = w
;   May w be the width of a stripe: no variable that a task changes?
FUNC width_ok
    test rdi, rdi
    jz .yes
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_INT
    je .yes
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_BINOP
    je .binop
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret
.var:
    mov rax, [rdi + CExpr.var]
    cmp byte [rax + CVar.is_ref], 0
    je .yes
    cmp byte [rax + CVar.par_written], 0
    sete al
    movzx eax, al
    ret
.binop:
    push rbx
    mov rbx, rdi
    mov rdi, [rbx + CExpr.a]
    call width_ok
    test al, al
    jz .binop_out
    mov rdi, [rbx + CExpr.b]
    call width_ok
.binop_out:
    pop rbx
    ret

; static CExpr *outer_place(Access *a, CExpr *root)     rdi = a, rsi = root
;   The place the access goes to, as written out here: root with the fixed steps after it.
;   rbx = a, r12 = the place so far, r13d = i
FUNC outer_place
    FENTER 0
    mov rbx, rdi
    mov rdi, rsi
    call ce_copy
    mov r12, rax
    xor r13d, r13d
.loop:
    cmp r13d, [rbx + Access.nstatic]
    jge .done
    mov rdi, [rbx + Access.steps + r13*8]
    call ce_copy
    mov [rax + CExpr.a], r12
    mov r12, rax
    inc r13d
    jmp .loop
.done:
    mov rax, r12
    FLEAVE

; static void analyze_region(Region *r)           rdi = r
;   Looks at every use the tasks of a region make of the outer variables and reports the
;   first pair that could collide. A loop that passes the checks gets its lists made
;   private before the tasks start.
;   rbx = r, r12d = i, r13 = w (a use that changes), r14d = k, r15 = a (the other use)
;   [rsp] = error_count on entry, [rsp+4] = a flag, [rsp+8] = VEC(Access *) done
%define AR_NERR     0
%define AR_FLAG     4
%define AR_DONE     8
FUNC analyze_region
    FENTER 32
    mov rbx, rdi
    mov [reg], rdi
    mov dword [accs + VEC_len], 0
    xor r12d, r12d
.tasks:
    cmp r12d, [rbx + Region.ntasks]
    jge .tasks_done
    mov [cur_task], r12d
    mov rax, [rbx + Region.tasks]
    mov rax, [rax + r12*8]
    mov rdi, [rax + Func.body]
    mov esi, [rax + Func.nbody]
    call an_stmts
    inc r12d
    jmp .tasks
.tasks_done:
    mov eax, [error_count]
    mov [rsp + AR_NERR], eax
    cmp byte [rbx + Region.is_loop], 0
    je .block

    ; ---- a loop: every change must go to the pass's own element
    xor r12d, r12d
.own_loop:
    cmp r12d, [accs + VEC_len]
    jge .own_done
    movsxd r13, r12d
    imul r13, r13, Access_size
    add r13, [accs + VEC_data]
    cmp dword [r13 + Access.kind], 1
    jne .own_next
    cmp qword [r13 + Access.own], 0
    je .own_bad
    mov rdi, [r13 + Access.width]
    call width_ok
    test al, al
    jnz .own_next
.own_bad:
    mov rax, [r13 + Access.outer]
    mov rcx, [rax + CVar.name]
    mov r8, rcx
    LOCLD rdi, esi, r13 + Access.loc
    cmp dword [r13 + Access.nsteps], 0
    jne .own_part
    STR rdx, "every pass of this parallel loop would change `%s`; give each pass its own variable inside the loop, or combine results with `reduce (%s: ...)`"
    jmp .report
.own_part:
    mov eax, [r13 + Access.nstatic]
    cmp eax, [r13 + Access.nsteps]
    jge .own_same_part
    mov rax, [r13 + Access.steps + rax*8]
    cmp dword [rax + CExpr.kind], CE_MAP_GET
    jne .own_same_part
    STR rdx, "two passes of this parallel loop could change the map `%s` at the same time; build a list by position instead, or keep the map in a `Mutex`"
    jmp .report
.own_same_part:
    STR rdx, "two passes of this parallel loop could change the same part of `%s`; a pass may change only the element at its own position, as in `%s[i]` with `for i, x in ...`"
.report:
    xor eax, eax
    call error_at
    jmp .return
.own_next:
    inc r12d
    jmp .own_loop
.own_done:

    ; ---- ... and nothing may look at what other passes may be changing
    xor r12d, r12d
.w_loop:
    cmp r12d, [accs + VEC_len]
    jge .w_done
    movsxd r13, r12d
    imul r13, r13, Access_size
    add r13, [accs + VEC_data]
    cmp dword [r13 + Access.kind], 1
    jne .w_next
    xor r14d, r14d
.a_loop:
    cmp r14d, [accs + VEC_len]
    jge .w_next
    movsxd r15, r14d
    imul r15, r15, Access_size
    add r15, [accs + VEC_data]
    mov rax, [r15 + Access.outer]
    cmp rax, [r13 + Access.outer]
    jne .a_next
    mov rdi, r15
    mov rsi, r13
    call diverge
    test al, al
    jnz .a_next
    cmp dword [r15 + Access.kind], 2        ; the length does not change
    jne .a_check
    mov eax, [r15 + Access.nsteps]
    cmp eax, [r15 + Access.nstatic]
    jne .a_check
    cmp eax, [r13 + Access.nstatic]
    jle .a_next
.a_check:
    mov rdi, r15
    mov rsi, r13
    call same_own
    test al, al
    jnz .a_next
    mov rax, [r15 + Access.outer]
    mov rcx, [rax + CVar.name]
    mov r8d, [r13 + Access.loc + Loc.line]
    LOCLD rdi, esi, r15 + Access.loc
    cmp dword [r15 + Access.kind], 1
    jne .a_use
    STR rdx, "two passes of this parallel loop could change the same part of `%s`: it is reached here by a different index than on line %d"
    jmp .a_report
.a_use:
    STR rdx, "this uses `%s` while other passes of the parallel loop are changing it (line %d); a pass may only use the element at its own position"
.a_report:
    xor eax, eax
    call error_at
    jmp .return
.a_next:
    inc r14d
    jmp .a_loop
.w_next:
    inc r12d
    jmp .w_loop
.w_done:
    jmp .after

    ; ---- a block: what one statement changes, no other may use
.block:
    xor r12d, r12d
.b_w:
    cmp r12d, [accs + VEC_len]
    jge .return
    movsxd r13, r12d
    imul r13, r13, Access_size
    add r13, [accs + VEC_data]
    cmp dword [r13 + Access.kind], 1
    jne .b_w_next
    xor r14d, r14d
.b_a:
    cmp r14d, [accs + VEC_len]
    jge .b_w_next
    movsxd r15, r14d
    imul r15, r15, Access_size
    add r15, [accs + VEC_data]
    mov rax, [r15 + Access.outer]
    cmp rax, [r13 + Access.outer]
    jne .b_a_next
    mov eax, [r15 + Access.task]
    cmp eax, [r13 + Access.task]
    je .b_a_next
    mov rdi, r15
    mov rsi, r13
    call diverge
    test al, al
    jnz .b_a_next
    cmp dword [r15 + Access.kind], 1
    jne .b_report
    cmp r14d, r12d
    jl .b_a_next                    ; reported from the other side
.b_report:
    mov rax, [r15 + Access.outer]
    mov rcx, [rax + CVar.name]
    mov r8d, [r13 + Access.loc + Loc.line]
    STR r9, "used"
    cmp dword [r15 + Access.kind], 1
    jne .b_say
    STR r9, "changed"
.b_say:
    LOCLD rdi, esi, r15 + Access.loc
    STR rdx, "`%s` is changed by one statement of this `parallel` block (line %d) and %s by another; the statements run at the same time, so they must use different variables"
    xor eax, eax
    call error_at
    jmp .return
.b_a_next:
    inc r14d
    jmp .b_a
.b_w_next:
    inc r12d
    jmp .b_w

    ; ---- the lists whose elements the passes change get private storage before the
    ; ---- passes start, and the passes then change them in place without asking whether
    ; ---- they are shared
.after:
    mov eax, [error_count]
    cmp eax, [rsp + AR_NERR]
    jne .return
    mov qword [rsp + AR_DONE + VEC_data], 0
    mov qword [rsp + AR_DONE + VEC_len], 0      ; len and cap
    xor r12d, r12d
.p_loop:
    cmp r12d, [accs + VEC_len]
    jge .return
    movsxd r13, r12d
    imul r13, r13, Access_size
    add r13, [accs + VEC_data]      ; a
    cmp qword [r13 + Access.own], 0
    je .p_next
    mov dword [rsp + AR_FLAG], 0    ; written: some change goes to the same own element
    xor r14d, r14d
.p_written:
    cmp r14d, [accs + VEC_len]
    jge .p_written_done
    movsxd r15, r14d
    imul r15, r15, Access_size
    add r15, [accs + VEC_data]
    cmp dword [r15 + Access.kind], 1
    jne .p_written_next
    mov rax, [r15 + Access.outer]
    cmp rax, [r13 + Access.outer]
    jne .p_written_next
    mov rdi, r13
    mov rsi, r15
    call same_own
    test al, al
    jz .p_written_next
    mov dword [rsp + AR_FLAG], 1
.p_written_next:
    inc r14d
    jmp .p_written
.p_written_done:
    cmp dword [rsp + AR_FLAG], 0
    je .p_next
    mov eax, [r13 + Access.nstatic]
    mov r14, [r13 + Access.steps + rax*8]       ; ix
    cmp qword [r13 + Access.width], 0
    je .p_no_width
    mov byte [r14 + CExpr.par_check], 1
    mov rax, [r13 + Access.width]
    mov [r14 + CExpr.c], rax
    mov rax, [r13 + Access.own]
    mov [r14 + CExpr.var], rax
.p_no_width:
    cmp dword [r13 + Access.kind], 1
    jne .p_next
    mov byte [r14 + CExpr.no_cow], 1
    mov dword [rsp + AR_FLAG], 0    ; seen
    xor r15d, r15d
.p_seen:
    cmp r15d, [rsp + AR_DONE + VEC_len]
    jge .p_seen_done
    mov rax, [rsp + AR_DONE + VEC_data]
    mov rdi, [rax + r15*8]
    mov rax, [rdi + Access.outer]
    cmp rax, [r13 + Access.outer]
    jne .p_seen_next
    mov eax, [rdi + Access.nstatic]
    cmp eax, [r13 + Access.nstatic]
    jne .p_seen_next
    mov rsi, r13
    call diverge
    test al, al
    jnz .p_seen_next
    mov dword [rsp + AR_FLAG], 1
.p_seen_next:
    inc r15d
    jmp .p_seen
.p_seen_done:
    cmp dword [rsp + AR_FLAG], 0
    jne .p_next
    lea rdi, [rsp + AR_DONE]
    mov rsi, r13
    call vec_push8
    movsxd rax, dword [r13 + Access.task]       ; root = the argument the task's capture was made from
    mov rcx, [rbx + Region.closures]
    mov r14, [rcx + rax*8]          ; clo
    xor eax, eax                    ; root
    xor ecx, ecx
    mov rsi, [r14 + CExpr.fn]
    mov rsi, [rsi + Func.captures]
    mov rdx, [r14 + CExpr.args]
.p_root:
    cmp ecx, [r14 + CExpr.nargs]
    jge .p_root_done
    mov rdi, [rsi + rcx*8]
    cmp rdi, [r13 + Access.inner]
    jne .p_root_next
    mov rax, [rdx + rcx*8]
.p_root_next:
    inc ecx
    jmp .p_root
.p_root_done:
    test rax, rax
    jz .p_next
    mov rdi, r13
    mov rsi, rax
    call outer_place
    mov r9, rax                     ; u = cs_expr(ce_intr(I_LIST_UNIQUE, t_void, r->loc, 1, place))
    mov edi, I_LIST_UNIQUE
    mov rsi, [t_void]
    LOCLD rdx, ecx, rbx + Region.loc
    mov r8d, 1
    xor eax, eax
    call ce_intr
    mov rdi, rax
    call cs_expr
    mov r14, rax                    ; u
    mov r15, [rbx + Region.prep]    ; the prep block gets one more statement
    movsxd rdi, dword [r15 + CStmt.nbody]
    inc rdi
    shl rdi, 3
    call xalloc
    mov r13, rax                    ; the new body
    mov rdi, rax
    mov rsi, [r15 + CStmt.body]
    movsxd rdx, dword [r15 + CStmt.nbody]
    shl rdx, 3
    ccall memcpy
    movsxd rax, dword [r15 + CStmt.nbody]
    mov [r13 + rax*8], r14
    inc dword [r15 + CStmt.nbody]
    mov [r15 + CStmt.body], r13
.p_next:
    inc r12d
    jmp .p_loop
.return:
    FLEAVE

; ---------------------------------------------------------------------------
; Contracts change nothing
;
; The prover drops a contract's test when it can prove the condition. That is only right
; if working the condition out has no effect of its own, so a contract may not change a
; variable or an object, print, or call anything that does.
; ---------------------------------------------------------------------------

; void note_contract_cond(CExpr *c, const char *what)      rdi = c, rsi = what
;   Remembers a condition to be tested once the effects of all functions are known.
FUNC note_contract_cond
    sub rsp, 24                     ; a Cond at [rsp]
    mov [rsp + Cond.c], rdi
    mov [rsp + Cond.what], rsi
    lea rdi, [conds]
    mov rsi, rsp
    mov edx, Cond_size
    call vec_push_n
    add rsp, 24
    ret

; static void cond_fail(Loc loc, const char *why)          rdi:rsi = loc, rdx = why
;   Reports the first problem of the condition (and only that one).
FUNC cond_fail
    cmp byte [cond_bad], 0
    jne .ret
    mov byte [cond_bad], 1
    mov rcx, rdx
    mov r8, [cond_kind]
    STR rdx, "a contract must not change anything, but this %s. The compiler leaves a proved `%s` out of the program, so its condition must have no effect"
    xor eax, eax
    sub rsp, 8
    call error_at
    add rsp, 8
.ret:
    ret

; static void cond_locals_expr(CExpr *e)              rdi = e
;   Collects the variables that statement blocks inside the condition declare.
;   rbx = e, r12d = i
FUNC cond_locals_expr
    test rdi, rdi
    jz .nil
    FENTER 0
    mov rbx, rdi
    cmp dword [rbx + CExpr.kind], CE_BLOCK
    jne .not_block
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    call cond_locals_in
.not_block:
    mov rdi, [rbx + CExpr.a]
    call cond_locals_expr
    mov rdi, [rbx + CExpr.b]
    call cond_locals_expr
    xor r12d, r12d
.args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call cond_locals_expr
    inc r12d
    jmp .args
.done:
    FLEAVE
.nil:
    ret

; static void cond_locals_in(CStmt **ss, int n)       rdi = ss, esi = n
;   rbx = ss, r12d = n, r13d = i, r14 = the statement
FUNC cond_locals_in
    FENTER 0
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.loop:
    cmp r13d, r12d
    jge .done
    mov r14, [rbx + r13*8]
    cmp dword [r14 + CStmt.kind], CS_LET
    jne .not_let
    lea rdi, [cond_locals]
    mov rsi, [r14 + CStmt.var]
    call vec_push8
.not_let:
    mov rdi, [r14 + CStmt.e]
    call cond_locals_expr
    mov rdi, [r14 + CStmt.body]
    mov esi, [r14 + CStmt.nbody]
    call cond_locals_in
    mov rdi, [r14 + CStmt.els]
    mov esi, [r14 + CStmt.nels]
    call cond_locals_in
    mov rdi, [r14 + CStmt.step]
    mov esi, [r14 + CStmt.nstep]
    call cond_locals_in
    inc r13d
    jmp .loop
.done:
    FLEAVE

; static bool cond_own_place(CExpr *p)                rdi = p
;   A place that the condition made for itself may be changed; anything else may not.
FUNC cond_own_place
.loop:
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_INDEX
    je .step
    cmp eax, CE_MAP_GET
    je .step
    cmp eax, CE_TUPLE_GET
    je .step
    cmp eax, CE_OPT_GET
    je .step
    mov eax, 1                      ; a temporary value
    ret
.field:
    mov rax, [rdi + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_CLASS
    je .no
.step:
    mov rdi, [rdi + CExpr.a]
    jmp .loop
.var:
    mov rsi, [rdi + CExpr.var]
    mov rcx, [cond_locals + VEC_data]
    mov edx, [cond_locals + VEC_len]
    xor eax, eax
.find:
    cmp eax, edx
    jge .no
    cmp [rcx + rax*8], rsi
    je .yes
    inc eax
    jmp .find
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static void cond_expr(CExpr *e)                     rdi = e
;   rbx = e, r12d = i / k, r13d = eff, r14 = what, r15 = who; [rsp] = g
FUNC cond_expr
    test rdi, rdi
    jz .nil
    cmp byte [cond_bad], 0
    jne .nil
    FENTER 16
    mov rbx, rdi
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_INTR
    je .intr
    JCALL eax, .call
    cmp eax, CE_BLOCK
    je .block
    jmp .rec
.intr:
    mov edi, [rbx + CExpr.op]
    call intr_writes
    test al, al
    jz .intr_io
    cmp dword [rbx + CExpr.nargs], 0
    je .intr_io
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax]
    call cond_own_place
    test al, al
    jnz .intr_io
    LOCLD rdi, esi, rbx + CExpr.loc
    STR rdx, "changes a list, map or set"
    call cond_fail
.intr_io:
    mov edi, [rbx + CExpr.op]
    call intr_io
    test rax, rax
    jz .intr_stream
    mov rdx, rax
    LOCLD rdi, esi, rbx + CExpr.loc
    call cond_fail
.intr_stream:
    cmp dword [rbx + CExpr.op], I_STREAM_NEXT
    jne .rec
    mov rax, [rbx + CExpr.args]
    mov rax, [rax]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .stream_bad
    mov rax, [rax + CExpr.var]
    cmp byte [rax + CVar.fresh_stream], 0
    jne .rec
.stream_bad:
    LOCLD rdi, esi, rbx + CExpr.loc
    STR rdx, "takes a value from a stream"
    call cond_fail
    jmp .rec
.call:
    xor r12d, r12d
.call_args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .scan
    mov rdi, rbx
    mov esi, r12d
    call call_writes_arg
    test al, al
    jz .call_next
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call cond_own_place
    test al, al
    jnz .call_next
    LOCLD rdi, esi, rbx + CExpr.loc
    STR rdx, "calls a function that changes what it is given"
    call cond_fail
.call_next:
    inc r12d
    jmp .call_args
.scan:                              ; the first function that could be called and has effects
    xor r13d, r13d                  ; eff
    xor r14d, r14d                  ; what
    xor r15d, r15d                  ; who
    xor r12d, r12d
.func_loop:
    cmp r12d, [all_funcs + VEC_len]
    jge .scan_done
    mov rax, [all_funcs + VEC_data]
    mov rax, [rax + r12*8]
    mov [rsp], rax
    cmp dword [rax + Func.state], 2
    jne .func_next
    cmp dword [rax + Func.effects], 0
    je .func_next
    mov ecx, [rbx + CExpr.kind]
    cmp ecx, CE_CALL
    je .h_call
    cmp ecx, CE_CALL_VIRT
    je .h_virt
    cmp ecx, CE_CALL_IFACE
    je .h_iface
    cmp byte [rax + Func.address_taken], 0      ; a function value
    je .func_next
    mov rcx, [rbx + CExpr.a]
    mov rcx, [rcx + CExpr.type]
    cmp [rax + Func.ftype], rcx
    jne .func_next
    jmp .hit
.h_call:
    cmp rax, [rbx + CExpr.fn]
    jne .func_next
    jmp .hit
.h_virt:
    mov rdi, rax
    mov rsi, [rbx + CExpr.fn]
    call overrides
    test al, al
    jz .func_next
    jmp .hit
.h_iface:
    cmp byte [rax + Func.is_method], 0
    je .func_next
    mov rcx, [rax + Func.decl]
    test rcx, rcx
    jz .func_next
    mov rdi, [rbx + CExpr.type2]
    call type_info
    movsxd rcx, dword [rbx + CExpr.index]
    imul rcx, rcx, Method_size
    add rcx, [rax + TypeInfo.methods]
    mov rcx, [rcx + Method.name]
    mov rax, [rsp]
    mov rdx, [rax + Func.decl]
    cmp [rdx + FuncDecl.name], rcx
    jne .func_next
.hit:
    test r13d, r13d
    jnz .func_next
    mov rax, [rsp]
    mov r13d, [rax + Func.effects]
    mov r14, [rax + Func.eff_what]
    mov r15, rax
.func_next:
    inc r12d
    jmp .func_loop
.scan_done:
    test r13d, r13d
    jz .rec
    cmp byte [r15 + Func.is_lambda], 0
    jne .lambda
    STR rdi, "`%s`"
    mov rsi, [r15 + Func.name]
    xor eax, eax
    call xfmt
    mov rsi, rax
    jmp .say
.lambda:
    STR rsi, "a function value"
.say:
    STR rdi, "calls %s, which %s"
    mov rdx, r14
    xor eax, eax
    call xfmt
    mov rdx, rax
    LOCLD rdi, esi, rbx + CExpr.loc
    call cond_fail
    jmp .rec
.block:
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    call cond_stmts
.rec:
    mov rdi, [rbx + CExpr.a]
    call cond_expr
    mov rdi, [rbx + CExpr.b]
    call cond_expr
    cmp dword [rbx + CExpr.kind], CE_INDEX
    je .no_c
    mov rdi, [rbx + CExpr.c]
    call cond_expr
.no_c:
    cmp dword [rbx + CExpr.kind], CE_BLOCK
    jne .rec_args
    cmp dword [rbx + CExpr.index], 0
    jne .done                       ; a quantifier's own parts are not looked at
.rec_args:
    xor r12d, r12d
.args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call cond_expr
    inc r12d
    jmp .args
.done:
    FLEAVE
.nil:
    ret

; static void cond_stmts(CStmt **ss, int n)           rdi = ss, esi = n
;   rbx = ss, r12d = n, r13d = i, r14 = the statement
FUNC cond_stmts
    FENTER 0
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.loop:
    cmp r13d, r12d
    jge .done
    cmp byte [cond_bad], 0
    jne .done
    mov r14, [rbx + r13*8]
    cmp dword [r14 + CStmt.kind], CS_ASSIGN
    jne .rest
    mov rdi, [r14 + CStmt.target]
    call cond_own_place
    test al, al
    jnz .rest
    LOCLD rdi, esi, r14 + CStmt.loc
    STR rdx, "assigns to a variable"
    call cond_fail
.rest:
    mov rdi, [r14 + CStmt.e]
    call cond_expr
    mov rdi, [r14 + CStmt.target]
    call cond_expr
    mov rdi, [r14 + CStmt.body]
    mov esi, [r14 + CStmt.nbody]
    call cond_stmts
    mov rdi, [r14 + CStmt.els]
    mov esi, [r14 + CStmt.nels]
    call cond_stmts
    mov rdi, [r14 + CStmt.step]
    mov esi, [r14 + CStmt.nstep]
    call cond_stmts
    inc r13d
    jmp .loop
.done:
    FLEAVE

; static void check_contract_conditions(void)
;   Tests every condition noted, each with its own list of local variables.
;   r12d = i, rbx = the condition
FUNC check_contract_conditions
    FENTER 0
    xor r12d, r12d
.loop:
    cmp r12d, [conds + VEC_len]
    jge .done
    movsxd rbx, r12d
    shl rbx, 4                      ; sizeof(Cond) = 16
    add rbx, [conds + VEC_data]
    mov dword [cond_locals + VEC_len], 0
    mov rdi, [rbx + Cond.c]
    call cond_locals_expr
    mov rax, [rbx + Cond.what]
    mov [cond_kind], rax
    mov byte [cond_bad], 0
    mov rdi, [rbx + Cond.c]
    call cond_expr
    inc r12d
    jmp .loop
.done:
    FLEAVE

; void check_parallel_regions(void)
;   After the whole program is checked: work out what every function changes, test the
;   contract conditions, and see whether the tasks of each region could collide.
;   rbx = region, r12d = i, r13d = k, r14d = bad
FUNC check_parallel_regions
    FENTER 0
    call compute_effects
    mov byte [effects_known], 1
    call check_contract_conditions
    xor r12d, r12d
.region:
    cmp r12d, [regions + VEC_len]
    jge .done
    movsxd rbx, r12d
    imul rbx, rbx, Region_size
    add rbx, [regions + VEC_data]
    xor r14d, r14d
    xor r13d, r13d
.task:
    test r14d, r14d
    jnz .tasks_done
    cmp r13d, [rbx + Region.ntasks]
    jge .tasks_done
    mov rax, [rbx + Region.tasks]
    mov rax, [rax + r13*8]
    test dword [rax + Func.effects], EFF_GLOBAL | EFF_HEAP
    jz .task_next
    LOCLD rdi, esi, rax + Func.eff_loc
    mov rcx, [rax + Func.eff_what]
    STR rdx, "in parallel code, this %s; two tasks could do that at the same moment"
    xor eax, eax
    call error_at
    mov r14d, 1
.task_next:
    inc r13d
    jmp .task
.tasks_done:
    test r14d, r14d
    jnz .next
    mov rdi, rbx
    call analyze_region
.next:
    inc r12d
    jmp .region
.done:
    FLEAVE

section .note.GNU-stack noalloc noexec nowrite progbits
