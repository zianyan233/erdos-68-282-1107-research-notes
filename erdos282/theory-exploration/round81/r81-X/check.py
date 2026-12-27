# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt, gcd


def ceiling(x):
    """Smallest n for which 1/n^2 <= x."""
    n = 1 + isqrt((x.denominator - 1) // x.numerator)
    assert x * n * n >= 1 and x * (n - 1) ** 2 < 1
    return n


def strict(x):
    n = 1 + isqrt(x.denominator // x.numerator)
    assert x * n * n > 1 and x * (n - 1) ** 2 <= 1
    return n


def delta(a):
    return Q(1, a*a) - Q(1, (a+1)**2)


def endpoints():
    comparisons = 0
    for a in range(5, 505):
        x = Q(1, a*a)
        assert strict(x) == a+1 and ceiling(x) == a
        r = x - Q(1, strict(x)**2)
        assert r == delta(a) and 0 < r < Q(1, (a+1)**2)
        # Compare the two dynamics up to the next endpoint or a finite cap.
        ordinary = r
        for _ in range(8):
            n = ceiling(ordinary)
            if ordinary == Q(1, n*n):
                assert r == ordinary and strict(r) == n+1
                break
            assert strict(r) == n
            r -= Q(1, strict(r)**2)
            ordinary -= Q(1, n*n)
            assert r == ordinary and r > 0
            comparisons += 1
    print("endpoint strict/ordinary comparisons", comparisons)


def resonance():
    cases = Counter()
    # 2A(t)+1 = (s*t+c)^2+b; include half-integral translations.
    for s, c, b in product(range(2, 10, 2), (Q(0), Q(1, 2), Q(1)), range(-3, 4)):
        b = Q(b) - c*c
        for t in range(100, 180):
            v = s*t + c
            u = v*v + b
            if u.denominator != 1 or u.numerator % 2 == 0:
                continue
            a = (int(u)-1)//2
            r = delta(a)
            assert 1/r == (u*u-1)**2/(16*u)
            f = v**3 / 4 + 3*b*v/8
            n = ceiling(r)
            if f.denominator != 1:
                assert n == -((-f.numerator)//f.denominator)
                cases["nonintegral"] += 1
            elif 3*b*b > 8:
                assert n == f+1
                cases["offset tends to one"] += 1
            else:
                assert n == f
                # Exact identity for the first uncancelled coefficient.
                gap_num = 16*u*f*f - (u*u-1)**2
                assert gap_num == ((8-3*b*b)*v**4 + (16*b-7*b**3)*v*v - 4*(b*b-1)**2)/4
                new_r = r - Q(1, n*n)
                scaled = new_r * v**10/(4*(8-3*b*b))
                assert abs(scaled-1) < Q(1, 100)
                cases["tiny offset"] += 1
            assert r > Q(1, n*n)
    assert len(cases) == 3
    print("quadratic labels", dict(cases))


def local():
    norms = lifts = 0
    for p in (3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71):
        sq = {a*a % p for a in range(1, p)}
        counts = Counter((a*a + b*b) % p for a in range(1, p) for b in range(1, p))
        assert counts[0] == 0
        for c in range(1, p):
            assert counts[c] == p+1-4*(c in sq)
            norms += 1
        for n in range(1, p):
            vals = {(-pow(n+j*p, -2, p*p)) % (p*p) for j in range(p)}
            assert len(vals) == p and len({v % p for v in vals}) == 1
            lifts += 1
    print("nonzero norm fibers and unit lifts", norms, lifts)


def rays():
    count = 0
    for a, b in product(range(1, 12), repeat=2):
        if gcd(a, b) != 1:
            continue
        for t in range(100, 200):
            r = Q(a, b*t*t)
            n = ceiling(r)
            one = isqrt(a)**2 == a and isqrt(b)**2 == b and t % isqrt(a) == 0
            assert (r * n * n == 1) == one
            count += 1
    print("rational ray checks", count)


if __name__ == "__main__":
    assert __debug__
    endpoints()
    resonance()
    local()
    rays()

