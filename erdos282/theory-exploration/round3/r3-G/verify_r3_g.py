# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Finite checks only. Run with python3 -B, without -O."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, gcd, isqrt, lcm

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def dist(a, m):
    b = a % m
    return min(b, m-b)


def band(d, n, a):
    return [Q(dist(a, k**d), k**d) for k in range(n+1, 2*n+1)]


def shells():
    # [EXACT COMPUTATION] Whole finite windows, not an asymptotic cutoff.
    for d, n in [(1, 32), (2, 8), (2, 16), (3, 8)]:
        mods = [k**d for k in range(n+1, 2*n+1)]
        L = lcm(*mods)
        weights = [L//m for m in mods]
        lo, hi = n**(d+1), n**(d+2)
        worst, hits = n*L, n
        for a in range(lo, hi):
            r = [dist(a, m) for m in mods]
            worst = min(worst, sum(x*w for x, w in zip(r, weights)))
            hits = min(hits, sum(32*x >= m for x, m in zip(r, mods)))
        assert 16*worst >= n*L and 16*hits >= n
        print(f"d={d} N={n} [{lo},{hi}): min_mean={Q(worst,n*L)} min_hits={hits}/{n}")
    # [EXACT COMPUTATION] All probes in this fixed band can alias above it.
    assert not any(band(2, 16, lcm(*(k*k for k in range(17, 33)))))


def values(coeff, bits):
    return [sum(v for mask, v in coeff.items() if x & mask == mask)
            for x in range(1 << bits)]


def difference(f, mask, base):
    assert not (mask & base)
    return sum((-1)**((mask ^ s).bit_count()) * f[base | s]
               for s in range(mask+1) if s & mask == s)


def cubes():
    # [EXACT COMPUTATION] Overlapping high terms, arbitrary common shift;
    # check all faces, every modulus and each descending subtraction.
    b = 6
    c = {0: -12345, 1: 5000, 3: -14131, 6: 16384, 7: -8000,
         11: 63000, 19: -4097, 28: 32001, 49: 5503, 56: 5555}
    checks = 0
    for degree in (3, 2, 1):
        f = values(c, b)
        assert all(difference(f, s, 0) == c.get(s, 0) for s in range(1 << b))
        for mask in [s for s in c if s.bit_count() == degree]:
            faces = [x for x in range(1 << b) if not (mask & x)]
            assert all(difference(f, mask, x) == c[mask] for x in faces)
            for m in [k*k for k in range(17, 33)]:
                assert dist(c[mask], m)*len(faces) <= sum(dist(v, m) for v in f)
                checks += 1
            assert 16*sum(band(2, 16, c[mask])) >= 16
        c = {s: v for s, v in c.items() if s.bit_count() < degree}
    assert len(set(values(c, b))) == 1
    print(f"cube: {checks} coefficient/modulus inequalities; descent to constant")


def nonlinear():
    # [EXACT COMPUTATION] Nonidentical biases; no independence of adjacent outputs.
    n = 9
    p = {i: Q(1, i+1) for i in range(2, n+2)}
    a = {i: factorial(i)**2 for i in range(2, n+2)}
    weights, tail, mod = {}, {}, a[n+1]
    for bits in product((0, 1), repeat=n):
        x = dict(enumerate(bits, 2))
        w = Q(1)
        for i, bit in x.items():
            w *= p[i] if bit else 1-p[i]
        active = tuple(i for i in range(2, n+1) if x[i] and x[i+1])
        t = sum(a[i] for i in active)
        assert 2*t < mod
        assert t not in weights or weights[t][0] == active
        weights[t] = (active, weights.get(t, ((), 0))[1] + w)
        if active:
            j = active[-1]
            assert a[j] <= t < 2*a[j]
            tail[j] = tail.get(j, 0) + w
        for k in range(2, n+2):
            assert t % (k*k) == sum(a[i] for i in active if i < k) % (k*k)
    assert sum(w for _, w in weights.values()) == 1
    for i in range(2, n+1):
        q = p[i]*p[i+1]
        assert sum(w for active, w in weights.values() if i in active) == q
        assert q*Q(1, 2) <= tail[i] <= q
    print(f"adjacent factorial series: {2**n} inputs, {len(weights)} outputs, exact mass=1")


def actual_schedule():
    # [EXACT COMPUTATION] First two actual factorial coefficients, all biases
    # below are exact. All later terms vanish at every modulus tested here.
    m = [2**(2**i) for i in (2, 3, 4)]
    assert m == [16, 256, 65536]
    a, b = [factorial(k)**2 for k in m[:2]]
    assert b % a == 0 and b > 3*a
    law = {}
    for x, y, z in product((0, 1), repeat=3):
        t = a*x*y + b*y*z
        law[t] = law.get(t, 0) + Q(1, 8)
    assert law == {0: Q(5, 8), a: Q(1, 8), b: Q(1, 8), a+b: Q(1, 8)}
    assert law[a+b] != (law[a]+law[a+b])*(law[b]+law[a+b])
    checks = 0
    for n in range(2, 65):
        for k in range(2, 9):
            assert n*k <= m[-1]
            error = Q(0)
            for t, mass in law.items():
                centered = (t+n*n//2) % (n*n) - n*n//2
                if (centered-t) % k:
                    error += mass
            cost = sum(mass*Q(dist(t, (k*n)**2), (k*n)**2) for t, mass in law.items())
            assert error <= 2*k*k*cost
            checks += 1
    print(f"actual factorial schedule: four masses; {checks} remote recovery bounds")


def trace(x, square):
    rows = []
    while x:
        floor = (x.denominator + x.numerator-1)//x.numerator
        digit = (isqrt(floor-1)+1)**2 if square else (floor | 1)
        assert not rows or digit > rows[-1][1]
        rows.append((x, digit))
        x -= Q(1, digit)
        assert x >= 0 and len(rows) <= 2
    return rows


def shadows():
    for square, first, B in [(False, 5, 45), (True, 9, 25)]:
        m = 7
        u = 1 + (6 if square else 2)*B*m
        x, y = Q(1, first)+Q(1, B), Q(1, first)+Q(1, B*u*u)
        X, Y = trace(x, square), trace(y, square)
        assert [v for _, v in X] == [first, B]
        assert [v for _, v in Y] == [first, B*u*u]
        for (s, _), (t, _) in zip(X, Y):
            assert t.denominator == s.denominator*u*u and s-t == x-y
            assert (s.numerator-t.numerator) % m == (s.denominator-t.denominator) % m == 0
        j = (x-y)*Q(u*u, m)
        assert j.denominator == 1 and gcd(j.numerator, u) == 1
        delta = x.numerator*y.denominator-y.numerator*x.denominator
        assert delta == x.denominator**2*m*j and delta % m == 0
        N = 1
        while (N+1)**3 <= delta:
            N += 1
        assert N**3 <= delta < N**4
        hits = sum(32*v >= 1 for v in band(2, N, delta))
        assert 16*hits >= N
        print(f"{'square' if square else 'odd'}: x={x} y={y} det={delta} hits={hits}/{N}")


if __name__ == "__main__":
    shells()
    cubes()
    nonlinear()
    actual_schedule()
    shadows()
    print("[EXACT COMPUTATION] PASS (finite instances only)")
