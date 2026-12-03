/* A small C library used by examples/c_checksums.csafe. */
#include <stdint.h>
#include <stddef.h>

static inline uint32_t fnv1a(const char *s) {
    uint32_t h = 2166136261u;
    for (; *s; s++) { h ^= (unsigned char)*s; h *= 16777619u; }
    return h;
}

static inline uint32_t adler32(const char *s) {
    uint32_t a = 1, b = 0;
    for (; *s; s++) { a = (a + (unsigned char)*s) % 65521; b = (b + a) % 65521; }
    return (b << 16) | a;
}

static inline uint32_t crc32(const char *s) {
    uint32_t crc = 0xFFFFFFFFu;
    for (; *s; s++) {
        crc ^= (unsigned char)*s;
        for (int k = 0; k < 8; k++) crc = (crc >> 1) ^ (0xEDB88320u & (0u - (crc & 1u)));
    }
    return ~crc;
}

/* Sum and maximum of an array that CSafe passes as pointer + length. */
static inline int64_t array_sum(const int64_t *xs, int64_t n) {
    int64_t t = 0;
    for (int64_t i = 0; i < n; i++) t += xs[i];
    return t;
}

/* Divide with remainder; the remainder comes back through a pointer. */
static inline int64_t divmod(int64_t a, int64_t b, int64_t *rem) {
    *rem = a % b;
    return a / b;
}
