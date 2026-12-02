#include <cstdio>
#include <cstdint>
int main() {
    int64_t best = 0, best_len = 0;
    for (int64_t start = 1; start < 3000000; start++) {
        int64_t n = start, steps = 1;
        while (n != 1) {
            if (n % 2 == 0) n = n / 2; else n = 3 * n + 1;
            steps++;
        }
        if (steps > best_len) { best_len = steps; best = start; }
    }
    printf("%lld %lld\n", (long long)best, (long long)best_len);
}
