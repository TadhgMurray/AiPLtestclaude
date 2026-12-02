// The `csafe` command.
#include "core.h"
#include "x64.h"
#include <libgen.h>
#include <limits.h>
#include <sys/wait.h>
#include <unistd.h>

static void usage(void) {
    fprintf(stderr,
        "usage:\n"
        "  csafe build FILE.csafe [-o OUT]   build an executable\n"
        "  csafe run FILE.csafe [ARGS...]    build and run\n"
        "  csafe check FILE.csafe            check only, build nothing\n"
        "options:\n"
        "  --backend B     `c` (the default): generate C and build it with clang;\n"
        "                  `native`: write the x86-64 executable directly, with no other tool\n"
        "  --emit-c PATH   also keep the generated C at PATH\n"
        "  --opt N         C optimization level 0-3 (default 2)\n"
        "  --quiet         do not print warnings\n"
        "  --explain       print what was proved and what is still checked at run time\n"
        "  --strict        every obligation must be proved\n"
        "  --checked       test proved obligations at run time anyway (to check the prover)\n"
        "  --no-prove      skip the prover: every obligation is checked at run time\n");
    exit(2);
}

static int run_wait(char **argv) {
    pid_t pid = fork();
    if (pid < 0) fatal("cannot start `%s`", argv[0]);
    if (pid == 0) {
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
    if (argc < 3) usage();
    const char *cmd = argv[1];
    bool is_build = strcmp(cmd, "build") == 0, is_run = strcmp(cmd, "run") == 0, is_check = strcmp(cmd, "check") == 0;
    if (!is_build && !is_run && !is_check) usage();
    const char *file = NULL, *out = NULL, *emit_path = NULL;
    int opt = 2;
    bool explain = false, native = false;
    int rest = argc;
    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) out = argv[++i];
        else if (strcmp(argv[i], "--emit-c") == 0 && i + 1 < argc) emit_path = argv[++i];
        else if (strcmp(argv[i], "--backend") == 0 && i + 1 < argc) {
            const char *b = argv[++i];
            if (strcmp(b, "native") == 0) native = true;
            else if (strcmp(b, "c") == 0) native = false;
            else usage();
        }
        else if (strcmp(argv[i], "--opt") == 0 && i + 1 < argc) opt = atoi(argv[++i]);
        else if (strcmp(argv[i], "--quiet") == 0) quiet_warnings = true;
        else if (strcmp(argv[i], "--explain") == 0) explain = true;
        else if (strcmp(argv[i], "--strict") == 0) opt_strict = true;
        else if (strcmp(argv[i], "--checked") == 0) opt_checked = true;
        else if (strcmp(argv[i], "--no-prove") == 0) opt_no_prove = true;
        else if (!file) { file = argv[i]; if (is_run) { rest = i + 1; break; } }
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

    check_program(file);
    prove_program();
    if (explain) { prove_report(); fflush(stdout); }
    if (is_check) return 0;

    if (native) {
        // the run-time image is built with the compiler and kept next to it
        const char *env_img = getenv("CSAFE_NATIVE_RT");
        rt_load_image(env_img ? env_img : xfmt("%s/csafe_rt.bin", exe_dir));
        char tmp_exe[] = "/tmp/csafe_run_XXXXXX";
        if (!out) {
            if (is_run) {
                int fd = mkstemp(tmp_exe);
                if (fd < 0) fatal("cannot create a temporary file");
                close(fd);
                out = tmp_exe;
            } else {
                const char *base = strrchr(file, '/');
                base = base ? base + 1 : file;
                const char *dot = strrchr(base, '.');
                out = xstrndup(base, dot ? (size_t)(dot - base) : strlen(base));
            }
        }
        x64_build(out);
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
    }
    FILE *f = fopen(cpath, "wb");
    if (!f) fatal("cannot write `%s`", cpath);
    fwrite(c, 1, strlen(c), f);
    fclose(f);

    char tmp_exe[] = "/tmp/csafe_run_XXXXXX";
    if (!out) {
        if (is_run) {
            int fd = mkstemp(tmp_exe);
            if (fd < 0) fatal("cannot create a temporary file");
            close(fd);
            out = tmp_exe;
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
    vec_push(cargs, xfmt("-I%s", rt_dir));
    // extra flags for the C compiler, used by the test suite to turn on sanitizers
    const char *extra = getenv("CSAFE_CFLAGS");
    if (extra) {
        char *copy = xstrndup(extra, strlen(extra));
        for (char *tok = strtok(copy, " "); tok; tok = strtok(NULL, " ")) vec_push(cargs, tok);
    }
    vec_push(cargs, (char *)cpath);
    vec_push(cargs, "-o");
    vec_push(cargs, (char *)out);
    vec_push(cargs, "-lm");
    vec_push(cargs, NULL);
    int rc = run_wait(cargs.data);
    if (!emit_path) unlink(tmp_c);
    if (rc != 0) fatal("the C compiler failed on the generated program; this is a bug in csafe (keep the C with --emit-c to inspect it)");
    if (!is_run) return 0;
    char **rargv = xalloc(sizeof(char *) * (size_t)(argc - rest + 2));
    rargv[0] = (char *)out;
    for (int i = rest; i < argc; i++) rargv[i - rest + 1] = argv[i];
    int status = run_wait(rargv);
    unlink(tmp_exe);
    return status;
}
