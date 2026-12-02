#include <cstdio>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <vector>
#include <algorithm>
int main() {
    std::vector<std::string> vocab = {"alpha", "beta", "gamma", "delta", "epsilon", "zeta", "eta", "theta", "iota", "kappa"};
    std::unordered_map<std::string, int64_t> counts;
    int64_t seed = 12345;
    for (int i = 0; i < 3000000; i++) {
        seed = (seed * 1103515245 + 12345) % 2147483648LL;
        std::string w = vocab[seed % 10] + std::to_string(seed % 50);
        counts[w] += 1;
    }
    std::vector<std::string> keys;
    for (auto &kv : counts) keys.push_back(kv.first);
    std::sort(keys.begin(), keys.end());
    int64_t total = 0;
    for (auto &k : keys) total += counts[k];
    printf("%zu %lld %s %lld\n", keys.size(), (long long)total, keys[0].c_str(), (long long)counts[keys[0]]);
}
