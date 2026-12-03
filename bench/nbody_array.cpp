#include <cstdio>
#include <cmath>
#include <array>
const size_t count = 5;
struct Body { std::array<double, 3> pos, vel; double mass; };
typedef std::array<Body, count> Bodies;
static double energy(const Bodies &bodies) {
    double e = 0.0;
    for (size_t i = 0; i < count; i++) {
        const Body &b = bodies[i];
        e += 0.5 * b.mass * (b.vel[0] * b.vel[0] + b.vel[1] * b.vel[1] + b.vel[2] * b.vel[2]);
        for (size_t j = i + 1; j < count; j++) {
            const Body &c = bodies[j];
            double dx = b.pos[0] - c.pos[0], dy = b.pos[1] - c.pos[1], dz = b.pos[2] - c.pos[2];
            e -= b.mass * c.mass / std::sqrt(dx * dx + dy * dy + dz * dz);
        }
    }
    return e;
}
static void advance(Bodies &bodies, double dt) {
    for (size_t i = 0; i < count; i++) {
        for (size_t j = i + 1; j < count; j++) {
            double dx = bodies[i].pos[0] - bodies[j].pos[0], dy = bodies[i].pos[1] - bodies[j].pos[1], dz = bodies[i].pos[2] - bodies[j].pos[2];
            double d2 = dx * dx + dy * dy + dz * dz;
            double mag = dt / (d2 * std::sqrt(d2));
            double mi = bodies[i].mass, mj = bodies[j].mass;
            bodies[i].vel[0] -= dx * mj * mag; bodies[i].vel[1] -= dy * mj * mag; bodies[i].vel[2] -= dz * mj * mag;
            bodies[j].vel[0] += dx * mi * mag; bodies[j].vel[1] += dy * mi * mag; bodies[j].vel[2] += dz * mi * mag;
        }
    }
    for (size_t i = 0; i < count; i++)
        for (size_t d = 0; d < 3; d++) bodies[i].pos[d] += dt * bodies[i].vel[d];
}
int main() {
    Bodies bodies = {{
        {{0.0, 0.0, 0.0}, {0.0, 0.0, 0.0}, 39.47},
        {{4.84, -1.16, -0.10}, {0.606, 2.81, -0.02}, 0.037},
        {{8.34, 4.12, -0.4}, {-1.01, 1.82, 0.008}, 0.011},
        {{12.89, -15.11, -0.22}, {1.08, 0.868, -0.01}, 0.0017},
        {{15.37, -25.9, 0.179}, {0.979, 0.594, -0.034}, 0.002}}};
    printf("%.9f\n", energy(bodies));
    for (int i = 0; i < 5000000; i++) advance(bodies, 0.01);
    printf("%.9f\n", energy(bodies));
}
