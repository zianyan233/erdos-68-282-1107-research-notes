# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact finite stress tests for R5-X, not a test of eventual termination."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def digit(r, last):
    assert r > 0
    a, b = r.numerator, r.denominator
    n = isqrt((b - 1) // a) + 1
    assert (n - 1)**2 * a < b <= n*n*a
    return max(last + 1, n)


def trace(q, limit):
    xs = []
    while q and len(xs) < limit:
        x = digit(q, xs[-1] if xs else 0)
        xs.append(x)
        q -= F(1, x*x)
        assert q >= 0
    return tuple(xs), q


def stop(xs):
    s = F(0)
    for n in reversed(xs):
        s += F(1, n*n)
        assert n == 1 or s * (n - 1)**2 < 1
    assert trace(s, len(xs)) == (tuple(xs), 0)
    return s


def rule():
    assert trace(F(0), 3) == ((), 0)
    assert trace(F(1), 3) == ((1,), 0)
    for n in range(2, 90):
        assert trace(F(1, n*n), 2) == ((n,), 0)
    xs, r = trace(F(1, 2), 14)
    assert xs[:3] == (2, 3, 4) and r > 0
    assert digit(F(1, 4), 0) == 2 and digit(F(1, 4), 2) == 3
    assert trace(F(3, 2), 15) == ((1,) + xs, r)
    assert stop((2, 5, 13, 910)) == F(58, 14**2)
    print("distinct rule: endpoints, 88 square boundaries, 14-step shift, R4 survivor")


def margin():
    def f(b):
        return 2*b**3 + 3*b*b - 9*b - 9

    a, b = F(196, 100), F(197, 100)
    assert f(a) < 0 < f(b)
    for _ in range(60):
        t = (a+b)/2
        if f(t) < 0:
            a = t
        else:
            b = t
    assert f(a) < 0 < f(b)
    assert F(37, 1000) < 2-b < 2-a < F(39, 1000)
    # At equality l=3/b, h=1+2b/3. Clear the equation l=b-1/h.
    for t in map(F, range(1, 11)):
        l, h = 3/t, 1+2*t/3
        assert (t-l-1/h)*t*(3+2*t) == f(t)
        assert (l+1)/(h*l-1) == 1
    hi, lo = F(58, 25), F(39, 25)
    assert F(599, 200)-1/F(149, 100) > hi
    assert F(399, 200)-1/hi > lo
    assert F(401, 200)-1/F(31, 10) < 1/(F(401, 200)-F(149, 100))
    cap = (lo+1)/(lo*hi-1) + F(21, 10)/(lo*hi)**4
    assert cap < F(99, 100)
    count = 0
    for bits in product("HL", repeat=11):
        if "LL" in "".join(bits):
            continue
        j = 10 if bits[-1] == "H" else 9
        w = F(21, 10)
        for i in range(j-7, j+1):
            assert i > 0
            w = (w+1)/(hi if bits[i] == "H" else lo)
        assert w < cap
        count += 1
    print("resonance: 0.037 < delta* < 0.039;", count, "admissible H/L strings; cap < 99/100")


def orders():
    # Test both time directions, with mixed degrees including 2,2.
    count = 0
    for ds in product((2, 3, 4), repeat=8):
        if (2, 2, 2) in zip(ds, ds[1:], ds[2:]):
            continue
        for seq in (ds, ds[::-1]):
            a, b = 0, 1
            u, v = (1, 0), (0, 1)
            for d in seq:
                a, b = b, d*b-a
                u, v = v, (d*v[0]-u[0], d*v[1]-u[1])
                assert b > a and gcd(a, b) == 1
                assert u[0]*v[1]-u[1]*v[0] == 1
                assert (u[1], v[1]) == (a, b)
            assert min(a, b) > 8
            count += 1
    # A zero marker shifted away from the singular value: f(z)=z-3.
    # At t=0, X_{-1}=2/z and X_1=z. Both residues can have poles at 3.
    for k in range(1, 21):
        z = 3+F(1, k)
        assert (z-3)**2*(1/(z-3)**2+1/(3*(2/z)-2)**2) == 1+z*z/4
    print("pole vectors:", count, "oriented degree lists; shifted double pole OK")


def family():
    a, b = 2, 3
    states = []
    for _ in range(10):
        c, rem = divmod(1+b**3, a)
        assert not rem and gcd(a, b) == gcd(b, c) == 1
        if a >= 14:
            assert b*b > a**5 and (a+2)**9 < b**4
            states.append(a)
        a, b = b, c
    assert states[:3] == [14, 915, 54718634]
    def word(bits):
        return tuple(x for m, e in zip(states, bits) for x in (m*m, (m+e)**3))
    values = {}
    for bits in product((1, 2), repeat=6):
        xs = word(bits)
        assert all(y*y >= x**3 for x, y in zip(xs, xs[1:]))
        r = stop(xs)
        assert 0 < r < F(1, 16)
        values[bits] = r
    assert len(set(values.values())) == 64
    for bits, s in values.items():
        longer = word(bits+(1, 2))
        t = stop(longer)
        assert 0 < t-s < F(2, states[6]**4)
        assert trace(t, 12) == (word(bits), t-s)
        assert trace(s, 16)[0] != longer
    print("exchange: 64 distinct 12-root stops and 64 strict 16-root extensions")


def controls():
    count = 0
    for D, b, g, u, v in ((2, 1, 1, 3, 2), (26, 5, 1, 51, 10)):
        for _ in range(15):
            b, g = u*b+D*v*g, v*b+u*g
            assert b*b+1 == D*g*g
            if g > 8:
                assert stop((5, 8, g, g*b)) == F(1, 25)+F(1, 64)+F(D, b*b)
                count += 1
    assert count == 29
    t, u = 5, 1
    for i in range(1, 30):
        d = 4*t*t+3
        z = t*d
        L = 4*z*z+3
        b, g = z*L, 2*u*(4*t*t+1)*(4*z*z+1)
        assert 2*(b*b+1) == 13*g*g
        s = stop((d, 6*z, g, g*b))
        assert s == F((36*t*t+1)*L*L+234, 36*b*b)
        if i == 29:
            assert d % 361 == 0 and (s*(6*b//19)**2).denominator == 1
        t, u = 51*t+260*u, 10*t+51*u
    # Varying RHS is a unit square but need not be minus one.
    M, T, L = 1024, 2, 4
    hits = set()
    for m in range(M+1, 2*M, 2):
        X = 1+T*m*L
        assert gcd(X, T*m) == 1 and 2*X*T < M*M
        r = X*pow(T, -1, m*m) % (m*m)
        assert (X**2-T**2*r**2) % (m*m) == 0
        assert (X**2+T**2) % m == 5
        hits.add(X)
    assert len(hits) == 512
    print("adverse controls: 29 negative Pell, 29 double Chebyshev, 512 varying RHS")


if __name__ == "__main__":
    rule()
    margin()
    orders()
    family()
    controls()
