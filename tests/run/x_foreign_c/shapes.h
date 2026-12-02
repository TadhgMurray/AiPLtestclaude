#include <stdlib.h>
#include <string.h>
typedef struct { double w, h; } rect;
static rect *rect_new(double w, double h) { rect *r = malloc(sizeof *r); r->w = w; r->h = h; return r; }
static double rect_area(const rect *r) { return r->w * r->h; }
static void rect_free(rect *r) { free(r); }
static long sum_longs(const long *xs, long n) { long s = 0; for (long i = 0; i < n; i++) s += xs[i]; return s; }
static void scale(double *xs, long n, double k) { for (long i = 0; i < n; i++) xs[i] *= k; }
static int divmod(int a, int b, int *rem) { *rem = a % b; return a / b; }
static const char *greeting(int formal) { return formal ? "Good day" : "hi"; }
static const char *maybe_name(int i) { return i == 0 ? "zero" : NULL; }
