#include <cstdio>
#include <cstdint>
#include <array>
const int64_t n = 400;
typedef std::array<std::array<double, n>, n> Matrix;
static void matmul(const Matrix &a, const Matrix &b, Matrix &c) {
    for (int64_t i = 0; i < n; i++)
        for (int64_t k = 0; k < n; k++) {
            double aik = a[i][k];
            for (int64_t j = 0; j < n; j++) c[i][j] += aik * b[k][j];
        }
}
int main() {
    Matrix a = {}, b = {}, c = {};
    for (int64_t i = 0; i < n; i++)
        for (int64_t j = 0; j < n; j++) { a[i][j] = (double)((i * n + j) % 7) * 0.5; b[i][j] = (double)((i * n + j) % 5) - 1.0; }
    matmul(a, b, c);
    double trace = 0;
    for (int64_t i = 0; i < n; i++) trace += c[i][i];
    printf("%.1f\n", trace);
}
