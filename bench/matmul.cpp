#include <cstdio>
#include <cstdint>
#include <vector>
static std::vector<double> matmul(const std::vector<double> &a, const std::vector<double> &b, int64_t n) {
    std::vector<double> c(n * n, 0.0);
    for (int64_t i = 0; i < n; i++)
        for (int64_t k = 0; k < n; k++) {
            double aik = a[i * n + k];
            for (int64_t j = 0; j < n; j++) c[i * n + j] += aik * b[k * n + j];
        }
    return c;
}
int main() {
    int64_t n = 400;
    std::vector<double> a(n * n), b(n * n);
    for (int64_t i = 0; i < n * n; i++) { a[i] = (double)(i % 7) * 0.5; b[i] = (double)(i % 5) - 1.0; }
    auto c = matmul(a, b, n);
    double trace = 0;
    for (int64_t i = 0; i < n; i++) trace += c[i * n + i];
    printf("%.1f\n", trace);
}
