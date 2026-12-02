#include <cstdio>
#include <cmath>
#include <vector>
struct Body { double x, y, z, vx, vy, vz, mass; };
static double energy(const std::vector<Body> &bodies) {
    double e = 0.0;
    size_t n = bodies.size();
    for (size_t i = 0; i < n; i++) {
        const Body &b = bodies[i];
        e += 0.5 * b.mass * (b.vx * b.vx + b.vy * b.vy + b.vz * b.vz);
        for (size_t j = i + 1; j < n; j++) {
            const Body &c = bodies[j];
            double dx = b.x - c.x, dy = b.y - c.y, dz = b.z - c.z;
            e -= b.mass * c.mass / std::sqrt(dx * dx + dy * dy + dz * dz);
        }
    }
    return e;
}
static void advance(std::vector<Body> &bodies, double dt) {
    size_t n = bodies.size();
    for (size_t i = 0; i < n; i++) {
        for (size_t j = i + 1; j < n; j++) {
            double dx = bodies[i].x - bodies[j].x, dy = bodies[i].y - bodies[j].y, dz = bodies[i].z - bodies[j].z;
            double d2 = dx * dx + dy * dy + dz * dz;
            double mag = dt / (d2 * std::sqrt(d2));
            double mi = bodies[i].mass, mj = bodies[j].mass;
            bodies[i].vx -= dx * mj * mag; bodies[i].vy -= dy * mj * mag; bodies[i].vz -= dz * mj * mag;
            bodies[j].vx += dx * mi * mag; bodies[j].vy += dy * mi * mag; bodies[j].vz += dz * mi * mag;
        }
    }
    for (size_t i = 0; i < n; i++) { bodies[i].x += dt * bodies[i].vx; bodies[i].y += dt * bodies[i].vy; bodies[i].z += dt * bodies[i].vz; }
}
int main() {
    std::vector<Body> bodies = {
        {0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 39.47},
        {4.84, -1.16, -0.10, 0.606, 2.81, -0.02, 0.037},
        {8.34, 4.12, -0.4, -1.01, 1.82, 0.008, 0.011},
        {12.89, -15.11, -0.22, 1.08, 0.868, -0.01, 0.0017},
        {15.37, -25.9, 0.179, 0.979, 0.594, -0.034, 0.002}};
    printf("%.9f\n", energy(bodies));
    for (int i = 0; i < 5000000; i++) advance(bodies, 0.01);
    printf("%.9f\n", energy(bodies));
}
