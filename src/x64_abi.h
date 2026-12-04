// What the native code generator and the native run-time image (runtime/native_rt.c)
// agree on: the layout of type descriptions and of the program header the image
// reads at start-up. Every field is 8 bytes, so offsets are index * 8.
#ifndef CSAFE_X64_ABI_H
#define CSAFE_X64_ABI_H

// csn_type.kind
enum {
    CSN_BOOL = 1, CSN_I8, CSN_I16, CSN_I32, CSN_I64, CSN_U8, CSN_U16, CSN_U32, CSN_U64,
    CSN_F64, CSN_F32, CSN_CHAR, CSN_STR, CSN_LIST, CSN_MAP, CSN_SET, CSN_FUNC, CSN_STREAM,
    CSN_RANGE, CSN_TUPLE, CSN_STRUCT, CSN_OPTP, CSN_OPTV, CSN_CLASS, CSN_IFACE, CSN_ENUM, CSN_BENUM,
    CSN_RECORD,          // a plain list of fields (closure captures, boxes)
    CSN_MUTEX, CSN_ATOMIC, CSN_WEAK,
    CSN_ARRAY,           // `nfields` values of type `elem`, one after another
    CSN_TASK, CSN_CHAN,
};

// csn_type: a cs_tdesc (7 words) followed by these words
#define CSN_T_SIZE      0     // td.size
#define CSN_T_RETAIN    8
#define CSN_T_RELEASE   16
#define CSN_T_EQ        24
#define CSN_T_HASH      32
#define CSN_T_SHOW      40
#define CSN_T_CMP       48
#define CSN_T_KIND      56
#define CSN_T_ELEM      64    // list element, optional element, map key
#define CSN_T_VAL       72    // map value (0 for a set)
#define CSN_T_NAME      80
#define CSN_T_NFIELDS   88
#define CSN_T_FIELDS    96    // csn_field[]: { off, type, name }
#define CSN_T_NCASES    104
#define CSN_T_CASES     112   // csn_case[]: { name, nfields, fields }
#define CSN_T_CMPFN     120   // a type that lists `Ordered`: its order, `int f(T a, T b)` (the prelude's `__order` for the type)
#define CSN_T_CLS       128   // cs_class of a class, or of a struct's interface box
#define CSN_T_VOFF      136   // optional held by value: offset of the value
#define CSN_T_OBJSIZE   144   // boxed enum: size of the block
#define CSN_T_SHOWFN    152   // a type that lists `Printable`: its text, `string f(T x)` (the prelude's `__text` for the type)
#define CSN_T_WORDS     20

// the program header the image's main() reads (symbol `csn_prog`)
#define CSN_P_ENTRY     0     // int64_t (*)(void): runs the program, gives the exit status
#define CSN_P_LOCS      8     // const cs_loc *
#define CSN_P_FLAGS     16    // CSN_F_*
#define CSN_F_TRACE     1     // built with `--trace`
#define CSN_F_THREADS   2     // has parallel code or `spawn`, generated with the tests of cs_par_active: tasks may run on threads
#define CSN_P_WORDS     3
#define CSN_TRACE_KEPT  256   // cs_trace: the count of calls (8 bytes), then this many int32 places
#define CSN_TRACE_REQ   (8 + 4 * CSN_TRACE_KEPT)    // cs_trace.req: the place of a call that may fail its callee's `requires`, plus one

// What else of the image the generated code reads and writes (every thread runs generated code):
//   cs_par_active   int32, not zero while parallel tasks run and from the first `spawn` on: counts of users are then changed with `lock`
//   csn_tr_tpoff    int64, constant: where this thread's cs_trace (`cs_tr`) is, counted from the thread pointer (%fs:0)

// object layouts the generated code relies on
#define CSN_OBJ_HDR     24    // cs_obj: rc, cls, wk (the image is built with CS_WEAK)
#define CSN_MUTEX_VAL   64    // cs_mutex: rc, the lock, td, then the value
#define CSN_CLO_HDR     32    // cs_closure: rc, fn, drop, size
#define CSN_GEN_HDR     40    // cs_gen: rc, resume, drop, size, state (int32 at 32)
#define CSN_GEN_STATE   32
#define CSN_BENUM_TAG   8     // boxed enum: rc, int32 tag, payload from 16
#define CSN_BENUM_DATA  16
#define CSN_BUF_SIZE    128   // cs_buf: p, len, cap, small[104]
#endif
