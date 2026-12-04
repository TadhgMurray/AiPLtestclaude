// The `csafe` command.
#include "core.h"
#include "x64.h"
#include <libgen.h>
#include <limits.h>
#include <signal.h>
#include <sys/prctl.h>
#include <sys/wait.h>
#include <unistd.h>

// The version of the language and compiler; SPEC.md carries the same number.
#define CSAFE_VERSION "0.1.0"

static void usage(void) {
    fprintf(stderr,
        "usage:\n"
        "  csafe build FILE.csafe [-o OUT]   build an executable\n"
        "  csafe run FILE.csafe [ARGS...]    build and run\n"
        "  csafe check FILE.csafe            check only, build nothing\n"
        "  csafe test FILE.csafe [FILTER]    run the tests of the file, each in a process of its own\n"
        "  csafe doc FILE.csafe              print the public declarations and their `///` comments, as Markdown\n"
        "  csafe --version                   print the version, and which Z3 the prover uses\n"
        "options:\n"
        "  --backend B     `c` (the default): generate C and build it with clang;\n"
        "                  `native`: write the x86-64 executable directly, with no other tool\n"
        "  --emit-c PATH   also keep the generated C at PATH\n"
        "  --opt N         C optimization level 0-3 (default 2)\n"
        "  --quiet         do not print warnings\n"
        "  --color WHEN    colour in messages: `auto` (the default: only on a terminal), `always`, `never`\n"
        "  --messages HOW  `text` (the default), or `json`: one JSON object per message, for editors\n"
        "  --explain       print what was proved and what is still checked at run time\n"
        "  --explain-library  the same, listing the functions of the standard library that are used too\n"
        "  --strict        every obligation must be proved\n"
        "  --checked       test proved obligations at run time anyway (to check the prover)\n"
        "  --no-prove      skip the prover: every obligation is checked at run time\n"
        "  --no-z3         do not ask the Z3 solver about what the prover cannot settle\n"
        "                  (it is asked when CSAFE_Z3 names it, or `z3` is on PATH)\n"
        "  --library       (`check` only) also check the functions of the standard library modules\n"
        "                  it imports that the program does not use\n"
        "  --trace         when the program stops, it also lists the calls that led there (calls get slower)\n"
        "  --leak-check    the program says at its end which objects were never let go (needs `--backend c`)\n"
        "options of `test`:\n"
        "  --imports       also run the tests of the modules it imports (not those of the standard library)\n"
        "  --timeout N     a test that runs longer than N seconds fails (default 10)\n"
        "  --times         show how long each test took\n"
        "  --inputs N      how many inputs a test with `for (...)` is run with (default 100)\n"
        "  --seed N        where the made-up inputs start from (default 1)\n");
    exit(2);
}

// Temporary files to remove if the compiler is stopped by a signal before it is done.
static const char *stop_remove[2];
static void on_stop(int sig) {
    for (int i = 0; i < 2; i++) if (stop_remove[i]) unlink(stop_remove[i]);
    _exit(128 + sig);
}
static void remove_if_stopped(int slot, const char *path) {
    stop_remove[slot] = path;
    signal(SIGTERM, on_stop);
    signal(SIGINT, on_stop);
}

static int run_wait(char **argv) {
    pid_t pid = fork();
    if (pid < 0) fatal("cannot start `%s`", argv[0]);
    if (pid == 0) {
        prctl(PR_SET_PDEATHSIG, SIGTERM);       // if the compiler is killed, what it started stops too
        execvp(argv[0], argv);
        fprintf(stderr, "csafe: cannot run `%s`\n", argv[0]);
        _exit(127);
    }
    int status = 0;
    waitpid(pid, &status, 0);
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    return 128 + (WIFSIGNALED(status) ? WTERMSIG(status) : 0);
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--version") == 0) {
        printf("csafe %s\n", CSAFE_VERSION);
        printf("%s\n", z3_describe());
        return 0;
    }
    if (argc < 3) usage();
    const char *cmd = argv[1];
    bool is_build = strcmp(cmd, "build") == 0, is_run = strcmp(cmd, "run") == 0, is_check = strcmp(cmd, "check") == 0;
    bool is_test = strcmp(cmd, "test") == 0;
    if (strcmp(cmd, "doc") == 0) {
        if (argc != 3) usage();
        return print_doc(argv[2]);
    }
    if (!is_build && !is_run && !is_check && !is_test) usage();
    const char *file = NULL, *out = NULL, *emit_path = NULL, *filter = NULL;
    int opt = 2, timeout = 10, inputs = 100;
    long long seed = 1;
    bool explain = false, explain_lib = false, native = false, times = false;
    int rest = argc;
    if (is_test) opt_tests = 1;
    for (int i = 2; i < argc; i++) {
        if (is_test && strcmp(argv[i], "--imports") == 0) opt_tests = 2;
        else if (is_test && strcmp(argv[i], "--times") == 0) times = true;
        else if (is_test && strcmp(argv[i], "--inputs") == 0 && i + 1 < argc) {
            inputs = atoi(argv[++i]);
            if (inputs <= 0 || inputs > 100000) fatal("`--inputs` needs a whole number from 1 to 100000");
        }
        else if (is_test && strcmp(argv[i], "--seed") == 0 && i + 1 < argc) seed = atoll(argv[++i]);
        else if (is_test && strcmp(argv[i], "--timeout") == 0 && i + 1 < argc) {
            timeout = atoi(argv[++i]);
            if (timeout <= 0) fatal("`--timeout` needs a whole number of seconds above 0");
        }
        else if (strcmp(argv[i], "-o") == 0 && i + 1 < argc && !is_test) out = argv[++i];
        else if (strcmp(argv[i], "--emit-c") == 0 && i + 1 < argc) emit_path = argv[++i];
        else if (strcmp(argv[i], "--backend") == 0 && i + 1 < argc) {
            const char *b = argv[++i];
            if (strcmp(b, "native") == 0) native = true;
            else if (strcmp(b, "c") == 0) native = false;
            else usage();
        }
        else if (strcmp(argv[i], "--opt") == 0 && i + 1 < argc) opt = atoi(argv[++i]);
        else if (strcmp(argv[i], "--quiet") == 0) quiet_warnings = true;
        else if (strcmp(argv[i], "--color") == 0 && i + 1 < argc) {
            i++;
            if (strcmp(argv[i], "always") == 0) message_color = 1;
            else if (strcmp(argv[i], "never") == 0) message_color = 2;
            else if (strcmp(argv[i], "auto") == 0) message_color = 0;
            else fatal("unknown `--color` setting `%s` (use `auto`, `always` or `never`)", argv[i]);
        }
        else if (strcmp(argv[i], "--messages") == 0 && i + 1 < argc) {
            i++;
            if (strcmp(argv[i], "json") == 0) message_json = true;
            else if (strcmp(argv[i], "text") == 0) message_json = false;
            else fatal("unknown `--messages` setting `%s` (use `text` or `json`)", argv[i]);
        }
        else if (strcmp(argv[i], "--explain") == 0) explain = true;
        else if (strcmp(argv[i], "--explain-library") == 0) explain = explain_lib = true;
        else if (strcmp(argv[i], "--strict") == 0) opt_strict = true;
        else if (strcmp(argv[i], "--library") == 0 && is_check) opt_whole_library = true;
        else if (strcmp(argv[i], "--checked") == 0) opt_checked = true;
        else if (strcmp(argv[i], "--leak-check") == 0) opt_leak_check = true;
        else if (strcmp(argv[i], "--trace") == 0) opt_trace = true;
        else if (strcmp(argv[i], "--no-prove") == 0) opt_no_prove = true;
        else if (strcmp(argv[i], "--no-z3") == 0) opt_no_z3 = true;
        else if (!file) { file = argv[i]; if (is_run) { rest = i + 1; break; } }
        else if (is_test && !filter) filter = argv[i];
        else usage();
    }
    if (!file) usage();

    // where the standard library and the run-time header live: next to the compiler
    char exe[PATH_MAX];
    ssize_t n = readlink("/proc/self/exe", exe, sizeof exe - 1);
    if (n < 0) fatal("cannot find where the compiler is installed");
    exe[n] = 0;
    char *exe_dir = xstrndup(exe, (size_t)n);
    exe_dir = dirname(exe_dir);
    char *root = dirname(dirname(exe));
    const char *env_lib = getenv("CSAFE_LIB");
    lib_dir = env_lib ? env_lib : xfmt("%s/lib", root);
    const char *env_rt = getenv("CSAFE_RUNTIME");
    const char *rt_dir = env_rt ? env_rt : xfmt("%s/runtime", root);

    if (native && opt_leak_check) fatal("`--leak-check` needs `--backend c`: the native code generator does not count objects");
    check_program(file);
    prove_program();
    // a test that takes inputs is told apart from an input it cannot take by the calls a stop lists
    for (int i = 0; i < test_funcs.len; i++) if (test_funcs.data[i]->decl->ninputs) opt_trace = true;
    show_warnings();
    if (explain) { prove_report(explain_lib); fflush(stdout); }
    if (is_check && !emit_path) return 0;
    erase_conditions();

    if (native) {
        // the run-time image is built with the compiler and kept next to it
        const char *env_img = getenv("CSAFE_NATIVE_RT");
        rt_load_image(env_img ? env_img : xfmt("%s/csafe_rt.bin", exe_dir));
        char tmp_exe[] = "/tmp/csafe_run_XXXXXX";
        if (!out) {
            if (is_run || is_test) {
                int fd = mkstemp(tmp_exe);
                if (fd < 0) fatal("cannot create a temporary file");
                close(fd);
                out = tmp_exe;
                remove_if_stopped(1, tmp_exe);
            } else {
                const char *base = strrchr(file, '/');
                base = base ? base + 1 : file;
                const char *dot = strrchr(base, '.');
                out = xstrndup(base, dot ? (size_t)(dot - base) : strlen(base));
            }
        }
        x64_build(out);
        if (is_test) {
            int status = run_tests(out, filter, timeout, times, inputs, seed);
            unlink(tmp_exe);
            return status;
        }
        if (!is_run) return 0;
        char **rargv = xalloc(sizeof(char *) * (size_t)(argc - rest + 2));
        rargv[0] = (char *)out;
        for (int i = rest; i < argc; i++) rargv[i - rest + 1] = argv[i];
        int status = run_wait(rargv);
        unlink(tmp_exe);
        return status;
    }

    char *c = emit_c_program();
    char tmp_c[] = "/tmp/csafe_XXXXXX.c";
    const char *cpath = emit_path;
    if (!cpath) {
        int fd = mkstemps(tmp_c, 2);
        if (fd < 0) fatal("cannot create a temporary file");
        close(fd);
        cpath = tmp_c;
        remove_if_stopped(0, tmp_c);
    }
    FILE *f = fopen(cpath, "wb");
    if (!f) fatal("cannot write `%s`", cpath);
    fwrite(c, 1, strlen(c), f);
    fclose(f);
    if (is_check) return 0;         // `check --emit-c PATH`: write the C and stop

    char tmp_exe[] = "/tmp/csafe_run_XXXXXX";
    if (!out) {
        if (is_run || is_test) {
            int fd = mkstemp(tmp_exe);
            if (fd < 0) fatal("cannot create a temporary file");
            close(fd);
            out = tmp_exe;
            remove_if_stopped(1, tmp_exe);
        } else {
            const char *base = strrchr(file, '/');
            base = base ? base + 1 : file;
            const char *dot = strrchr(base, '.');
            out = xstrndup(base, dot ? (size_t)(dot - base) : strlen(base));
        }
    }
    const char *cc = getenv("CSAFE_CC");
    if (!cc) cc = "clang";
    VEC(char *) cargs = {0};
    vec_push(cargs, (char *)cc);
    vec_push(cargs, "-std=gnu11");
    vec_push(cargs, xfmt("-O%d", opt));
    vec_push(cargs, "-w");
    // a function with a big array among its variables touches every page of its stack as it
    // takes it, so that running out of stack is always met at the guard page
    vec_push(cargs, "-fstack-clash-protection");
    vec_push(cargs, xfmt("-I%s", rt_dir));
    // extra flags for the C compiler, used by the test suite to turn on sanitizers
    const char *extra = getenv("CSAFE_CFLAGS");
    if (extra) {
        char *copy = xstrndup(extra, strlen(extra));
        for (char *tok = strtok(copy, " "); tok; tok = strtok(NULL, " ")) vec_push(cargs, tok);
    }
    VEC(char *) pylibs = {0};
    if (program_uses_python) {
        // the Python that `python3-config` describes is built in
        const char *cfg = getenv("CSAFE_PYTHON_CONFIG");
        if (!cfg) cfg = "python3-config";
        for (int pass = 0; pass < 2; pass++) {
            FILE *pf = popen(xfmt("%s %s", cfg, pass == 0 ? "--includes" : "--embed --ldflags"), "r");
            char line[4096];
            bool got = false;
            if (pf) {
                while (fgets(line, sizeof line, pf)) {
                    char *copy = xstrndup(line, strlen(line));
                    for (char *tok = strtok(copy, " \t\n"); tok; tok = strtok(NULL, " \t\n")) {
                        got = true;
                        if (pass == 0) vec_push(cargs, tok); else vec_push(pylibs, tok);
                    }
                }
                pclose(pf);
            }
            if (!got) fatal("`import python` needs Python's development files; `%s` did not answer (set CSAFE_PYTHON_CONFIG to the right command)", cfg);
        }
    }
    // foreign code: headers next to the program are found, the C++ wrapper is built, libraries are linked
    char tmp_cpp[] = "/tmp/csafe_XXXXXX.cpp", tmp_obj[] = "/tmp/csafe_XXXXXX.o";
    if (foreign_imports.len) {
        char *fcopy = xstrndup(file, strlen(file));
        vec_push(cargs, xfmt("-I%s", dirname(fcopy)));
    }
    vec_push(cargs, (char *)cpath);
    if (foreign_cpp_source) {
        int fd = mkstemps(tmp_cpp, 4);
        if (fd < 0) fatal("cannot create a temporary file");
        FILE *w = fdopen(fd, "wb");
        fwrite(foreign_cpp_source, 1, strlen(foreign_cpp_source), w);
        fclose(w);
        fd = mkstemps(tmp_obj, 2);
        if (fd < 0) fatal("cannot create a temporary file");
        close(fd);
        const char *cxx = getenv("CSAFE_CXX");
        if (!cxx) cxx = "clang++";
        char *fcopy = xstrndup(file, strlen(file));
        char *xargs[] = { (char *)cxx, "-std=c++17", xfmt("-O%d", opt), "-w", xfmt("-I%s", dirname(fcopy)), "-c", tmp_cpp, "-o", tmp_obj, NULL };
        int xrc = run_wait(xargs);
        unlink(tmp_cpp);
        if (xrc != 0) { unlink(tmp_obj); fatal("the C++ compiler refused the code for the `import cpp` declarations; its messages are above"); }
        vec_push(cargs, tmp_obj);
        vec_push(cargs, "-lstdc++");
    }
    vec_push(cargs, "-o");
    vec_push(cargs, (char *)out);
    for (int i = 0; i < foreign_imports.len; i++)
        for (int k = 0; k < foreign_imports.data[i]->nlinks; k++) vec_push(cargs, xfmt("-l%s", foreign_imports.data[i]->links[k]));
    for (int i = 0; i < pylibs.len; i++) vec_push(cargs, pylibs.data[i]);
    vec_push(cargs, "-lm");
    if (program_uses_threads) vec_push(cargs, "-pthread");
    vec_push(cargs, NULL);
    int rc = run_wait(cargs.data);
    if (!emit_path) { unlink(tmp_c); stop_remove[0] = NULL; }
    if (foreign_cpp_source) unlink(tmp_obj);
    if (rc != 0) {
        if (is_run || is_test) unlink(tmp_exe);
        if (foreign_imports.len) fatal("the C compiler refused the program; if its messages above are about the `import c` declarations, they do not match the header");
        fatal("the C compiler failed on the generated program; this is a bug in csafe (keep the C with --emit-c to inspect it)");
    }
    if (is_test) {
        int status = run_tests(out, filter, timeout, times, inputs, seed);
        unlink(tmp_exe);
        return status;
    }
    if (!is_run) return 0;
    char **rargv = xalloc(sizeof(char *) * (size_t)(argc - rest + 2));
    rargv[0] = (char *)out;
    for (int i = rest; i < argc; i++) rargv[i - rest + 1] = argv[i];
    int status = run_wait(rargv);
    unlink(tmp_exe);
    return status;
}
