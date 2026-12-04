// Talking to the Z3 solver, for the obligations the prover's own method cannot settle
// (SPEC.md 11.7). Z3 is a separate program: one `z3 -in` process per compile, started the
// first time a question is put to it, and fed SMT-LIB 2 text through a socket. Nothing is
// linked, so the compiler builds and works the same where Z3 is not installed; it then
// simply has no one to ask, and every answer is "not shown".
//
// Where it is looked for: the path in CSAFE_Z3, else `z3` on PATH.
//
// Each question is a list of assertions. Z3 is asked whether they can all hold; only the
// answer `unsat` ("they cannot") counts. `sat`, `unknown`, an error, a time limit reached or
// no answer at all count as "not shown", so Z3 can only add proofs, never take one away.
// Each question has a limit of work (`rlimit`, the same on every machine, so the same
// program gets the same answers) and, behind it, a limit of time. A process that does not
// answer at all is stopped and not asked again during this compile.
#include "core.h"
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/prctl.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

bool opt_no_z3;

#define Z3_RLIMIT 400000        // Z3's own measure of work for one question: a fraction of a second
#define Z3_TIMEOUT_MS 2000      // and a limit of time behind it, for a machine much slower than that
#define Z3_WAIT_MS 10000        // a process that has said nothing for this long is stopped

static enum { Z3_UNTRIED, Z3_RUNNING, Z3_MISSING, Z3_BROKEN } z3_state;
static const char *z3_path;
static const char *z3_problem;          // why Z3 is not (or no longer) used
static int z3_fd = -1;
static pid_t z3_pid;
static long z3_asked, z3_unsat_count;

// The program to run: CSAFE_Z3, else `z3` in a directory of PATH. NULL if there is none.
static const char *z3_find(void) {
    const char *env = getenv("CSAFE_Z3");
    if (env && *env) {
        if (access(env, X_OK) == 0) return env;
        z3_problem = xfmt("CSAFE_Z3 is `%s`, which is not a program that can be run", env);
        return NULL;
    }
    const char *path = getenv("PATH");
    while (path && *path) {
        const char *end = strchr(path, ':');
        size_t n = end ? (size_t)(end - path) : strlen(path);
        const char *p = xfmt("%.*s/z3", (int)n, n ? path : ".");
        if (access(p, X_OK) == 0) return p;
        path = end ? end + 1 : NULL;
    }
    z3_problem = "no `z3` program was found (set CSAFE_Z3, or put `z3` on PATH)";
    return NULL;
}

static void z3_kill(const char *why) {
    if (z3_fd >= 0) close(z3_fd);
    z3_fd = -1;
    if (z3_pid > 0) { kill(z3_pid, SIGKILL); waitpid(z3_pid, NULL, 0); }
    z3_pid = 0;
    z3_state = Z3_BROKEN;
    z3_problem = why;
}

static bool z3_send(const char *s, size_t n) {
    while (n) {
        ssize_t w = send(z3_fd, s, n, MSG_NOSIGNAL);
        if (w < 0 && errno == EINTR) continue;
        if (w <= 0) return false;
        s += w;
        n -= (size_t)w;
    }
    return true;
}

static long now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (long)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

// Reads what Z3 says up to the line `end`. The answer is its first line; NULL if it said nothing in time.
static char *z3_read_answer(void) {
    static SB in;
    in.len = 0;
    long deadline = now_ms() + Z3_WAIT_MS;
    for (;;) {
        char *data = sb_str(&in);
        char *mark = strstr(data, "csafe-end\n");
        if (mark && (mark == data || mark[-1] == '\n')) {
            *mark = 0;
            char *nl = strchr(data, '\n');
            if (nl) *nl = 0;
            return data;
        }
        long left = deadline - now_ms();
        if (left <= 0) return NULL;
        struct pollfd p = { z3_fd, POLLIN, 0 };
        int r = poll(&p, 1, (int)left);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) return NULL;
        char buf[4096];
        ssize_t got = recv(z3_fd, buf, sizeof buf, 0);
        if (got < 0 && errno == EINTR) continue;
        if (got <= 0) return NULL;
        sb_putn(&in, buf, (size_t)got);
    }
}

static bool z3_start(void) {
    z3_path = z3_find();
    if (!z3_path) { z3_state = Z3_MISSING; return false; }
    int sv[2];
    if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv) < 0) { z3_state = Z3_BROKEN; z3_problem = "no socket for talking to it"; return false; }
    fflush(stdout);
    fflush(stderr);
    pid_t pid = fork();
    if (pid < 0) { close(sv[0]); close(sv[1]); z3_state = Z3_BROKEN; z3_problem = "it could not be started"; return false; }
    if (pid == 0) {
        prctl(PR_SET_PDEATHSIG, SIGKILL);       // it goes when the compiler goes
        dup2(sv[1], 0);
        dup2(sv[1], 1);
        int null = open("/dev/null", O_WRONLY);
        if (null >= 0) dup2(null, 2);
        execl(z3_path, "z3", "-in", "-smt2", (char *)NULL);
        _exit(127);
    }
    close(sv[1]);
    z3_fd = sv[0];
    z3_pid = pid;
    z3_state = Z3_RUNNING;
    const char *setup = xfmt("(set-option :print-success false)\n(set-option :rlimit %d)\n(set-option :timeout %d)\n"
                             "(echo \"csafe-end\")\n", Z3_RLIMIT, Z3_TIMEOUT_MS);
    if (!z3_send(setup, strlen(setup)) || !z3_read_answer()) {
        z3_kill(xfmt("`%s` could not be started, or did not answer", z3_path));
        return false;
    }
    return true;
}

// ---------------------------------------------------------------- answers already given

typedef struct { uint64_t h; const char *q; bool unsat; } Cached;
static Cached *cache;
static size_t cache_cap, cache_len;

static uint64_t text_hash(const char *s) {
    uint64_t h = 1469598103934665603ull;
    for (; *s; s++) { h ^= (unsigned char)*s; h *= 1099511628211ull; }
    return h;
}
static Cached *cache_slot(uint64_t h, const char *q) {
    if (!cache_cap) return NULL;
    for (size_t i = h & (cache_cap - 1); ; i = (i + 1) & (cache_cap - 1)) {
        if (!cache[i].q) return &cache[i];
        if (cache[i].h == h && strcmp(cache[i].q, q) == 0) return &cache[i];
    }
}
static void cache_put(uint64_t h, const char *q, bool unsat) {
    if (2 * (cache_len + 1) > cache_cap) {
        size_t old = cache_cap;
        Cached *prev = cache;
        cache_cap = cache_cap ? cache_cap * 2 : 256;
        cache = calloc(cache_cap, sizeof *cache);
        if (!cache) fatal("out of memory");
        for (size_t i = 0; i < old; i++) if (prev[i].q) *cache_slot(prev[i].h, prev[i].q) = prev[i];
        free(prev);
    }
    Cached *c = cache_slot(h, q);
    c->h = h;
    c->q = q;
    c->unsat = unsat;
    cache_len++;
}

// ---------------------------------------------------------------- asking

// `query` declares its constants and asserts facts. True only if Z3 answers that they cannot all hold.
bool z3_unsat(const char *query) {
    if (opt_no_z3) return false;
    uint64_t h = text_hash(query);
    Cached *c = cache_slot(h, query);
    if (c && c->q) return c->unsat;
    if (z3_state == Z3_UNTRIED) z3_start();
    if (z3_state != Z3_RUNNING) return false;
    z3_asked++;
    SB m = {0};
    sb_puts(&m, "(push)\n");
    sb_puts(&m, query);
    sb_puts(&m, "(check-sat)\n(pop)\n(echo \"csafe-end\")\n");
    bool sent = z3_send(m.data, m.len);
    free(m.data);
    char *ans = sent ? z3_read_answer() : NULL;
    if (!ans) {
        z3_kill(xfmt("`%s` stopped answering after %ld question%s", z3_path, z3_asked - 1, z3_asked == 2 ? "" : "s"));
        return false;
    }
    bool unsat = strcmp(ans, "unsat") == 0;
    if (unsat) z3_unsat_count++;
    cache_put(h, xstrndup(query, strlen(query)), unsat);
    return unsat;
}

// Can questions be asked? Starts Z3 the first time.
bool z3_ready(void) {
    if (opt_no_z3) return false;
    if (z3_state == Z3_UNTRIED) z3_start();
    return z3_state == Z3_RUNNING;
}

// The process is not needed once the prover is done.
void z3_stop(void) {
    if (z3_state != Z3_RUNNING) return;
    z3_send("(exit)\n", 7);
    close(z3_fd);
    z3_fd = -1;
    waitpid(z3_pid, NULL, 0);
    z3_pid = 0;
    z3_state = Z3_UNTRIED;          // (a later question would start it again)
}

// For `--explain`: why Z3 was not used, or NULL if nothing stood in its way.
const char *z3_not_used(void) {
    if (opt_no_z3) return NULL;
    if (z3_state == Z3_UNTRIED && !z3_path && !z3_find()) z3_state = Z3_MISSING;
    return z3_state == Z3_MISSING || z3_state == Z3_BROKEN ? z3_problem : NULL;
}

// For `csafe --version`: which Z3 would be used, and its own version line.
const char *z3_describe(void) {
    if (!z3_start()) return xfmt("z3: not used: %s", z3_problem);
    const char *q = "(get-info :version)\n(echo \"csafe-end\")\n";
    char *v = z3_send(q, strlen(q)) ? z3_read_answer() : NULL;
    const char *num = v ? strchr(v, '"') : NULL;     // (:version "4.13.0")
    const char *r = num ? xfmt("z3: %s, version %.*s", z3_path, (int)strcspn(num + 1, "\""), num + 1) : xfmt("z3: not used: %s does not answer", z3_path);
    z3_stop();
    return r;
}
