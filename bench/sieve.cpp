#include <cstdio>
#include <cstdint>
#include <vector>
static int64_t count_primes(int64_t n) {
    std::vector<char> composite(n, 0);
    int64_t count = 0;
    for (int64_t i = 2; i < n; i++) {
        if (!composite[i]) {
            count++;
            for (int64_t j = i * i; j < n; j += i) composite[j] = 1;
        }
    }
    return count;
}
int main() { printf("%lld\n", (long long)count_primes(30000000)); }
