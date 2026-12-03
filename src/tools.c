// `csafe test` runs the test blocks of a module; `csafe doc` prints what its `///` comments say.
#include "core.h"
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/prctl.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

// ---------------------------------------------------------------- csafe test

#define OUTPUT_KEPT (1 << 20)       // what a test prints beyond this is cut off

typedef struct {
    int status;                     // exit status, or -1
    int signal;                     // the signal that ended it, or 0
    bool timed_out;
    SB out;                         // what it printed, to the output and the error output together
    bool cut;
    double secs;
} TestRun;

static double now_secs(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

// Runs `exe K` in a process of its own, with its output caught, for at most `timeout` seconds.
// For a test that takes inputs, `exe K SIZE SEED`.
static TestRun run_one(const char *exe, int k, int timeout, int size, long long seed) {
    TestRun r = { -1, 0, false, {0}, false, 0 };
    int fds[2];
    if (pipe(fds) < 0) fatal("cannot make a pipe to run a test");
    double t0 = now_secs();
    pid_t pid = fork();
    if (pid < 0) fatal("cannot start a test");
    if (pid == 0) {
        setpgid(0, 0);                          // the test and what it starts can be stopped together
        prctl(PR_SET_PDEATHSIG, SIGKILL);
        dup2(fds[1], 1);
        dup2(fds[1], 2);
        close(fds[0]);
        close(fds[1]);
        int null = open("/dev/null", 0);
        if (null >= 0) { dup2(null, 0); close(null); }
        char num[16], sz[16], sd[32];
        snprintf(num, sizeof num, "%d", k);
        snprintf(sz, sizeof sz, "%d", size);
        snprintf(sd, sizeof sd, "%lld", seed);
        if (size > 0) execl(exe, exe, num, sz, sd, (char *)NULL);
        else execl(exe, exe, num, (char *)NULL);
        _exit(127);
    }
    setpgid(pid, pid);
    close(fds[1]);
    double deadline = t0 + timeout;
    char buf[4096];
    for (;;) {
        double left = deadline - now_secs();
        if (left <= 0) { r.timed_out = true; break; }
        struct pollfd pf = { fds[0], POLLIN, 0 };
        int pr = poll(&pf, 1, (int)(left * 1000) + 1);
        if (pr < 0 && errno == EINTR) continue;
        if (pr == 0) continue;
        ssize_t n = read(fds[0], buf, sizeof buf);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        if (r.out.len + (size_t)n <= OUTPUT_KEPT) sb_putn(&r.out, buf, (size_t)n);
        else r.cut = true;
    }
    if (r.timed_out) kill(-pid, SIGKILL);
    close(fds[0]);
    int st = 0;
    while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
    if (!r.timed_out) kill(-pid, SIGKILL);     // anything it started and left running
    r.secs = now_secs() - t0;
    if (WIFEXITED(st)) r.status = WEXITSTATUS(st);
    else if (WIFSIGNALED(st)) r.signal = WTERMSIG(st);
    return r;
}

// Prints text with four spaces before each line.
static void indented(const char *s, size_t n) {
    bool start = true;
    for (size_t i = 0; i < n; i++) {
        if (start) { fputs(s[i] == '\n' ? "" : "    ", stdout); start = false; }
        putchar(s[i]);
        if (s[i] == '\n') start = true;
    }
    if (n && s[n - 1] != '\n') putchar('\n');
}

// The message of the stop in a test's output: what follows "stop: " on the last line that has it.
static const char *stop_message(TestRun *r) {
    const char *text = sb_str(&r->out), *found = NULL;
    for (const char *line = text; *line; ) {
        const char *end = strchr(line, '\n');
        size_t n = end ? (size_t)(end - line) : strlen(line);
        const char *m = NULL;
        if (n >= 6 && strncmp(line, "stop: ", 6) == 0) m = line + 6;
        else for (const char *q = line; q + 8 <= line + n; q++) if (strncmp(q, ": stop: ", 8) == 0) { m = q + 8; break; }
        if (m) found = xstrndup(m, (size_t)(line + n - m));
        line = end ? end + 1 : line + n;
    }
    return found;
}

// Whether a run of a test with inputs stopped because the input did not meet the `requires` of a
// function the test calls: then the input is not used. (Such tests are built with `--trace`,
// so the report says which call it was.)
static bool input_refused(TestRun *r, FuncDecl *t) {
    if (r->status != 70) return false;
    const char *m = stop_message(r);
    if (!m || strcmp(m, "requires failed") != 0) return false;
    const char *c = strstr(sb_str(&r->out), "note: called from `");
    if (!c) return false;
    const char *want = xfmt("note: called from `test \"%s\"`\n", t->test_name);
    return strncmp(c, want, strlen(want)) == 0;
}

// Why a run of a test failed, "" when its report says it, or NULL when it passed.
static const char *judge(FuncDecl *t, TestRun r, int timeout) {
    const char *why = NULL;
    if (r.timed_out) why = xfmt("it did not finish within %d second%s (`--timeout N` sets the limit)", timeout, timeout == 1 ? "" : "s");
        else if (r.signal) why = xfmt("it was ended by signal %d (%s)", r.signal, strsignal(r.signal));
        else if (r.status == 127 && !r.out.len) why = "it could not be started";
        else if (t->test_stops) {
            if (r.status == 0) why = "it was to stop, but it finished";
            else if (r.status != 70) why = xfmt("it was to stop, but it ended with exit status %d", r.status);
            else if (t->test_stop_text) {
                const char *m = stop_message(&r);
                if (!m || !strstr(m, t->test_stop_text)) why = xfmt("it stopped, but its message does not contain \"%s\"", t->test_stop_text);
            }
        } else if (r.status == 70) why = "";            // the stop's report says it
        else if (r.status != 0) why = xfmt("it ended with exit status %d", r.status);
    return why;
}

int run_tests(const char *exe, const char *filter, int timeout, bool times, int inputs, long long seed) {
    int passed = 0, failed = 0, left_out = 0;
    fflush(stdout);
    for (int k = 0; k < test_funcs.len; k++) {
        FuncDecl *t = test_funcs.data[k]->decl;
        if (filter && !strstr(t->test_name, filter)) { left_out++; continue; }
        TestRun r = { 0 };
        const char *why = NULL, *more = "";
        if (!t->ninputs) {
            r = run_one(exe, k, timeout, 0, 0);
            why = judge(t, r, timeout);
        } else {
            // inputs from small to larger, each from a seed of its own: the same every time
            int used = 0, refused = 0, tries = 0;
            double secs = 0;
            while (used < inputs && tries < inputs * 10) {
                int size = 1 + (tries % inputs) * 20 / inputs;
                r = run_one(exe, k, timeout, size, seed * 1000003 + tries);
                tries++;
                secs += r.secs;
                if (input_refused(&r, t)) { refused++; continue; }
                used++;
                why = judge(t, r, timeout);
                if (why) {
                    const char *w = xfmt("on its input number %d (the inputs come from `--seed %lld`)", used, seed);
                    why = *why ? xfmt("%s, %s", why, w) : xfmt("it failed %s", w);
                    break;
                }
            }
            r.secs = secs;
            if (!why && used == 0) {
                why = xfmt("none of the %d inputs it was given met the `requires` of what it calls", tries);
                r.out.len = 0;
            } else if (!why) more = refused ? xfmt(" (%d inputs, %d more did not meet a `requires`)", used, refused) : xfmt(" (%d inputs)", used);
        }
        const char *mod = opt_tests == 2 ? xfmt("%s: ", t->module->name) : "";
        const char *took = times ? xfmt("  (%.3f s)", r.secs) : "";
        if (!why) {
            passed++;
            printf("ok      %s%s%s%s\n", mod, t->test_name, more, took);
        } else {
            failed++;
            printf("FAILED  %s%s%s\n", mod, t->test_name, took);
            if (*why) printf("    %s\n", why);
            indented(r.out.data ? r.out.data : "", r.out.len);
            if (r.cut) printf("    (its output is cut off after %d bytes)\n", OUTPUT_KEPT);
        }
        fflush(stdout);
    }
    int ran = passed + failed;
    if (ran == 0) {
        if (filter && left_out) { printf("no test has \"%s\" in its name\n", filter); return 1; }
        printf("no tests\n");
        return 0;
    }
    printf("%d passed, %d failed", passed, failed);
    if (left_out) printf(", %d left out by the filter", left_out);
    printf("\n");
    return failed ? 1 : 0;
}

// ---------------------------------------------------------------- csafe doc

// The source text from `a` up to `b` (not included) on one line: comments dropped, spaces
// and line breaks made one space.
static const char *source_between(Loc a, Loc b) {
    const char *s = src_text(a.file);
    int line = 1, col = 1;
    SB out = {0};
    bool space = false, in_text = false;
    for (const char *p = s; *p; ) {
        bool after_a = line > a.line || (line == a.line && col >= a.col);
        bool before_b = line < b.line || (line == b.line && col < b.col);
        if (!before_b) break;
        if (after_a) {
            if (!in_text && p[0] == '/' && p[1] == '/') {
                while (*p && *p != '\n') p++;
                continue;
            }
            if (*p == '"' && (p == s || p[-1] != '\\')) in_text = !in_text;
            if (!in_text && (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r')) space = out.len > 0;
            else {
                if (space) sb_putc(&out, ' ');
                space = false;
                sb_putc(&out, *p);
            }
        }
        if (*p == '\n') { line++; col = 1; }
        else if (((unsigned char)*p & 0xC0) != 0x80) col++;
        p++;
    }
    return sb_str(&out);
}

static void doc_item(const char *level, Loc start, Loc end, const char *doc) {
    printf("%s `%s`\n\n", level, source_between(start, end));
    if (doc) printf("%s\n", doc);
}

int print_doc(const char *path) {
    char *text = read_file(path);
    if (!text) fatal("cannot read `%s`", path);
    const char *base = strrchr(path, '/');
    base = base ? base + 1 : path;
    const char *dot = strrchr(base, '.');
    const char *name = xstrndup(base, dot ? (size_t)(dot - base) : strlen(base));
    Module *m = parse_file(src_add(path, text), name, false);
    if (error_count) exit(1);
    printf("# %s\n\n", name);
    // the declarations in the order they are written
    int nf = 0, nt = 0, ng = 0;
    for (;;) {
        FuncDecl *f = nf < m->nfuncs ? m->funcs[nf] : NULL;
        TypeDecl *d = nt < m->ntypes ? m->types[nt] : NULL;
        GlobalDecl *g = ng < m->nglobals ? m->globals[ng] : NULL;
        if (!f && !d && !g) break;
        #define BEFORE(x, y) (!(y) || (x)->start.line < (y)->start.line || ((x)->start.line == (y)->start.line && (x)->start.col < (y)->start.col))
        if (f && BEFORE(f, d) && BEFORE(f, g)) {
            nf++;
            if (!f->is_private && strcmp(f->name, "main") != 0) doc_item("##", f->start, f->sig_end, f->doc);     // `main` is not called from outside
        } else if (d && BEFORE(d, g)) {
            nt++;
            if (d->is_private) continue;
            if (d->kind == D_ENUM && d->nmethods) {     // the cases end where the methods start: close the list for the reader
                printf("## `%s }`\n\n", source_between(d->start, d->sig_end));
                if (d->doc) printf("%s\n", d->doc);
            } else {
                doc_item("##", d->start, d->sig_end, d->doc);
            }
            // its members, in the order written
            int a = 0, b = 0, c = 0;
            for (;;) {
                FieldDecl *fd = a < d->nfields ? &d->fields[a] : NULL;
                FuncDecl *ct = b < d->nctors ? d->ctors[b] : NULL;
                FuncDecl *me = c < d->nmethods ? d->methods[c] : NULL;
                if (!fd && !ct && !me) break;
                if (fd && BEFORE(fd, ct) && BEFORE(fd, me)) { a++; if (!fd->is_private) doc_item("###", fd->start, fd->sig_end, fd->doc); }
                else if (ct && BEFORE(ct, me)) { b++; if (!ct->is_private) doc_item("###", ct->start, ct->sig_end, ct->doc); }
                else { c++; if (!me->is_private) doc_item("###", me->start, me->sig_end, me->doc); }
            }
        } else {
            ng++;
            if (!g->is_private) doc_item("##", g->start, g->sig_end, g->doc);
        }
        #undef BEFORE
    }
    return 0;
}
