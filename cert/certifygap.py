"""Independent fixed-point certificate. Standard library only. Run without -O."""
if not __debug__:
    raise ValueError("Assertions required.")
from functools import cache
from math import comb, factorial, isqrt
from fractions import Fraction as F
from itertools import combinations_with_replacement
S = 10 ** 68

class I:

    def __init__(self, l, h=None):
        self.l = l
        self.h = l if h is None else h
        assert type(self.l) == type(self.h) == int and self.l <= self.h

    def __repr__(a):
        return f'[{a.l // 10**53},{-(-a.h // 10**53)}]e-15'

    def __add__(a, b):
        b = iv(b)
        return I(a.l + b.l, a.h + b.h)
    __radd__ = __add__

    def __neg__(a):
        return I(-a.h, -a.l)

    def __sub__(a, b):
        return a + -b

    def __rsub__(a, b):
        return b + -a

    def __mul__(a, b):
        b = iv(b)
        p = (a.l * b.l, a.l * b.h, a.h * b.l, a.h * b.h)
        return I(min(p) // S, -(-max(p) // S))
    __rmul__ = __mul__

    def inv(a):
        assert a.l > 0
        return I(S * S // a.h, -(-S * S // a.l))

    def __truediv__(a, b):
        return a * iv(b).inv()

    def __rtruediv__(a, b):
        return b * a.inv()

    def __pow__(a, n):
        if n == 0:
            return iv(1)
        if n % 2:
            return a * a ** (n - 1)
        b = a ** (n // 2)
        return b * b

    def sqrt(a):
        return I(isqrt(S * a.l), 1 + isqrt(S * a.h))

def iv(x):
    if type(x) is I:
        return x
    if type(x) is int:
        return I(x * S)
    assert type(x) is F
    return I(x * S // 1, -(-x * S // 1))

def pad(n):
    return I(-10 ** (68 - n), 10 ** (68 - n))

def atanin(n):
    return sum((F((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)) for j in range(50)))
pi = iv(16 * atanin(5) - 4 * atanin(239)) + pad(67)
f0 = 1 / (2 * pi).sqrt()

def sincos(t):
    assert max(abs(t.l), abs(t.h)) < 2*S
    yy = t * t
    c = s = iv(1)
    for j in range(22, 0, -1):
        c = 1 - yy * c / (2 * j * (2 * j - 1))
        s = 1 - yy * s / (2 * j * (2 * j + 1))
    return (t * s + pad(42), c + pad(42))

def arcs(t):
    assert max(abs(t.l), abs(t.h)) < 34*S//100
    q = t * t
    v = iv(1)
    for j in range(24, 0, -1):
        v = 1 + q * v * (2 * j - 1) ** 2 / (2 * j * (2 * j + 1))
    return v * t + pad(22)

class Dual:

    def __init__(self, v, d=0):
        self.v = iv(v)
        self.d = iv(d)

    def __neg__(a):
        return Dual(-a.v, -a.d)

    def __add__(a, b):
        b = dual(b)
        return Dual(a.v + b.v, a.d + b.d)
    __radd__ = __add__

    def __sub__(a, b):
        return a + -b

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        b = dual(b)
        return Dual(a.v * b.v, a.v * b.d + a.d * b.v)
    __rmul__ = __mul__

    def __truediv__(a, b):
        b = dual(b)
        q = a.v / b.v
        return Dual(q, (a.d - q * b.d) / b.v)

    def sqrt(a):
        q = a.v.sqrt()
        return Dual(q, a.d / (2 * q))

def dual(x):
    return x if type(x) is Dual else Dual(x)

# Continuum check for the angle
N = 1024
step = pi / (2 * N)
P = iv(F(1, 4)) + arcs(iv(F(1, 3))) / (2 * pi)
A = B = P * P
si, co = (iv(0), iv(1))
vals = []
for j in range(N):
    sj, cj = sincos(step * (j + 1))
    si0, co0 = (I(si.l, sj.h), I(cj.l, co.h))
    si, co = (sj, cj)
    x = I(j * S, (j + 1) * S) * step
    s = Dual(si0, co0)
    c = Dual(co0, -si0)
    y = s * s
    T = (4 - y).sqrt()
    W = (9 - y).sqrt()
    D = 3 - y
    a = Dual(iv(F(1, 4)) + x / (2 * pi), 1 / (2 * pi))
    b = Dual(iv(F(1, 4)) - arcs(si0 / 3) / (2 * pi), -co0 / (2 * pi * W.v))
    ap = (a + b * c / W) / pi
    bp = ((b * (1 + y) * W - s * 2 * iv(2).sqrt() * P) / D - c * a) / (2 * T * pi)
    t = I(0, step.h)
    U = Dual(A + t * ap.v, ap.v)
    V = Dual(B + t * bp.v, bp.v)
    H = U + V * 2 * c / T
    hp = ap + bp * 2 * c / T - V * 6 * s / (T * T * T)
    val = (2 + y.v) * H.v ** 2 + c.v ** 2 * (2 * H.v * hp.d - 3 * hp.v ** 2)
    vals.append((val.l, j))
    A = A + step * ap.v
    B = B + step * bp.v
low, j = min(vals)

assert low > 1086315 * S // 10 ** 8
print('Angular lower bound, scaled by 10^12', low // 10**56)

# Gaussian integrals and coefficient table
table = [[422652, 394356, 108269, 131466, 57386],
         [385395, 487581, 117523, 147850, 70856],
         [355520, 570120, 133591, 158698, 86963],
         [330880, 644318, 154490, 166005, 104201]]

def pdf(x):
    assert max(abs(x.l), abs(x.h)) <= 10*S
    a = -x * x / 128
    v = iv(1)
    for j in range(60, 0, -1):
        v = 1 + a * v / j
    return f0 * (v + pad(65)) ** 64

def cdf(x, y):
    v = iv(1)
    for j in range(300, 0, -1):
        v = 1 + x * x * v / (2 * j + 1)
    return iv(F(1, 2)) + x * y * (v + pad(65))
J = {(k, p): iv(0) for k in range(4, 19) for p in range(2, min(6, k) + 1)}
for i in range(-160, 161):
    x = iv(F(i, 16))
    y = pdf(x)
    w = cdf(x, y)
    Y = [y ** p for p in range(7)]
    Z = [w ** p for p in range(18)]
    for k, p in J:
        J[k, p] += Y[p] * Z[k - p] / 16
for key in J:
    J[key] += pad(36)

@cache
def M(k, p, m):
    if not m:
        return J[k, p] if p > 1 else iv(F(1, k))
    return ((m - 1) * M(k, p, m - 2) if m >= 2 else iv(0)) / p + ((k - p) * M(k, p + 1, m - 1) / p if k > p else iv(0))

def times(a, b):
    z = [0] * (len(a) + len(b) - 1)
    for i, r in enumerate(a):
        for j, t in enumerate(b):
            z[i + j] += r * t
    return z
He = [[1], [0, 1], [-1, 0, 1], [0, -3, 0, 1], [3, 0, -6, 0, 1], [0, 15, 0, -10, 0, 1]]

def sumsq(k, d):
    z = iv(0)
    for tup in combinations_with_replacement(range(k), d):
        poly = [1]
        den = 1
        p = 1
        for i in range(k):
            r = tup.count(i)
            den *= factorial(r)
            if r:
                p += int(i > 0)
                poly = times(poly, He[r - int(i > 0)])
        val = sum((t * M(k, p, m) for m, t in enumerate(poly) if t))
        z += val ** 2 / den
    return k * k * z / (k - 1)
for k in range(4, 19):
    b = k * (k - 1) * J[k, 2]
    r = (k - 2) * J[k, 3] / (2 * J[k, 2])
    h = k * b * b / (k - 1) ** 2
    a = k * r * r / (2 * (k - 2))
    if k <= 8:
        coeff = [sumsq(k, d) / h for d in range(1, 6)]
        assert (coeff[0] - 1).l <= 0 <= (coeff[0] - 1).h
        assert (coeff[1] - a).l <= 0 <= (coeff[1] - a).h
    if 5 <= k <= 8:
        for exact, rounded in zip([h, a] + coeff[2:], table[k - 5]):
            err = exact * 10 ** 6 - rounded
            assert max(abs(err.l), abs(err.h)) < S
    if k >= 9:
        assert (h + a).l > 1021917 * S // 10 ** 6
    if k == 18:
        assert r.l > 1426923 * S // 10 ** 6
    if 5 <= k <= 8:
        print(k, h, *coeff[1:])
    if k >= 9:
        print(k, h + a, r)


# Rounded table tests
def bern(a, L=F(0), R=F(1)):
    n = len(a) - 1
    c = [sum((a[i] * comb(i, j) * (R - L) ** j * L ** (i - j) for i in range(j, n + 1))) for j in range(n + 1)]
    return min((sum((c[i] * F(comb(j, i), comb(n, i)) for i in range(j + 1))).l for j in range(n + 1)))
print('Bernstein test bounds, scaled by 10^12')
for k, row in enumerate(table, 5):
    h, alpha, a2, a3, a4 = [I((z - 1) * S // 10 ** 6, (z + 1) * S // 10 ** 6) for z in row]
    a = [iv(1), alpha, a2, a3, a4]
    l = 5 if k == 8 else 4
    assert (alpha * alpha - a2).l > 0
    x = h.inv()
    b = [(l - j) * a[j] for j in range(l)]
    upper = (l + 1) * x - x * x - sum(b)
    g = [-z for z in times(b, [1, -2 * alpha, alpha * alpha])[2:]]
    lower = bern(g, R=F(9, 10) if k == 5 else F(1))
    assert upper.l > 15 * S // 1000 and lower > 5 * S // 1000
    print(k, upper.l // 10**56, lower // 10**56)
    if k == 5:
        t = [-z for z in times(a, a)]
        for i in range(5):
            t[i] += (i + 1) * a[i]
        alt = bern(t, L=F(9, 10))
        assert alt > 59 * S // 1000
        print('Alternative lower endpoint', alt // 10**56)
