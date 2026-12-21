#pragma once
// Common strict-rounding arithmetic for the two finite checks.
#include <array>
#include <cmath>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <cfenv>
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "This certificate needs assertions and strict floating point."
#endif
static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits == 53);
using std::abs;
using std::array;
using std::max;
using std::min;
using std::printf;

// Closed intervals represented by midpoint +- radius.
// Binary64 round to nearest, no fast math. Tiny absolute padding covers underflows.
constexpr double fuzz = 0x1p-47, tiny = 1e-80;
inline double up(double a) { return a + abs(a) * fuzz + tiny; }
inline double down(double a) { return a - abs(a) * fuzz - tiny; }
struct I {
    double m, r;
    I(double m = 0, double r = 0) : m(m), r(r) { assert(abs(m) < 1e60 && r >= 0 && r < 1e60); }
    double hi() const { return up(m + r); }
    double lo() const { return down(m - r); }
    double mag() const { return up(abs(m) + r); }
    bool nz() const { return abs(m) > r; }
    bool has(double a) const { return a <= hi() && a >= lo(); }
    void out() const { printf(" [%.17g,%.17g]", lo(), hi()); }
};
inline I widen(double m, double r) { return I(m, up(r + fuzz * abs(m))); }
inline I edge(double a, double b) {
    double m = (a + b) / 2;
    return I(m, up(max(abs(m - a), abs(m - b))));
}
inline I clip(I x, I y) {
    double a = max(x.lo(), y.lo()), b = min(x.hi(), y.hi());
    if (a > b) {
        x.out();
        y.out();
        puts(" empty");
        abort();
    }
    return edge(a, b);
}
inline I operator+(I a, I b) { return widen(a.m + b.m, a.r + b.r); }
inline I operator-(I a) { return I(-a.m, a.r); }
inline I operator-(I a, I b) { return a + (-b); }
inline I operator*(I a, I b) { return widen(a.m * b.m, a.r * (abs(b.m) + b.r) + abs(a.m) * b.r); }
inline I operator/(I a, I b) {
    double d = abs(b.m) - b.r;
    assert(d > 1e-40);
    double m = a.m / b.m;
    return widen(m, (a.r + abs(m) * b.r) / d);
}
inline I operator/(I a, double b) {
    assert(abs(b) >= 1.);
    return widen(a.m / b, a.r / abs(b));
}
inline I sqr(I x) {
    if (x.nz()) {
        double l = down(abs(x.m) - x.r), h = x.mag();
        return edge(down(l * l), up(h * h));
    }
    double h = x.mag();
    return edge(0, up(h * h));
}
inline I root(I x) {
    assert(x.hi() > 0);
    return edge(down(sqrt(max(x.lo(), 0.))), up(sqrt(x.hi())));
}
const I pi(3.14159265358979323846, 1e-15), f0(.39894228040143267794, 1e-16);
const I c0 = f0 * f0, U = pi / 3;

// Elementary functions.
void cs1(double t, I &c, I &s) {
    assert(abs(t) < 2);
    I a = -sqr(t);
    c = I(1, 0.007);
    s = c;
    for (int i = 12; i > 0; i--) {
        c = 1 + c * a / (2 * i * (2 * i - 1));
        s = 1 + s * a / (2 * i * (2 * i + 1));
    }
    s = s * t;
}
void cs(I t, I &c, I &s) {
    cs1(t.m, c, s);
    I R(0, t.r), a = s * R, b = c * R;
    a.r = up(a.r + t.r * t.r / 2);
    b.r = up(b.r + t.r * t.r / 2);
    c = c - a;
    s = s + b;
}

// exp(-a) via degree 14 at a/256 and eight squarings.
I ex(double a) {
    if (a > 40) return I(0, 5e-18);
    assert(a >= -1);
    I z = I(a) / 256, q(1, .02);
    for (int i = 14; i; i--) q = 1 - z * q / i;
    for (int i = 0; i < 8; i++) q = q * q;
    return q;
}
