# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Finite checks for the R2-T paper, not an orbit limit test."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def prime(n):
    return n == 2 or (n > 2 and n % 2 == 1 and
                      all(n % i for i in range(3, isqrt(n) + 1, 2)))


def val(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def mod(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def char(x, p, degree=2):
    a = pow(mod(x, p), (p - 1) // degree, p)
    assert a in (1, p - 1)
    return 1 if a == 1 else -1


def total(roots):
    return sum((F(1, k*k) for k in roots), F(0))


def greedy(x, n, square=True):
    roots, states = [], [x]
    while x and len(roots) < n:
        assert x > 0
        k = (x.denominator - 1) // x.numerator
        k = isqrt(k) + 1 if square else (k + 1) | 1
        while k in roots:
            k += 1 if square else 2
        roots.append(k)
        x -= F(1, k*k if square else k)
        assert x >= 0
        states.append(x)
    return roots, states


def check(x, roots, pins, pairs):
    """[EXACT COMPUTATION] pins/pairs: p -> (exponent, vertex indices...)."""
    assert not (pins.keys() & pairs.keys())
    B = prod(p**row[0] for p, row in pins.items())
    a = B*B*x
    c = list(roots)
    rows = {**pins, **pairs}
    for p, (h, *sites) in rows.items():
        assert prime(p) and p % 4 == 1 and h >= 1
        assert len(set(sites)) == len(sites) == (1 if p in pins else 2)
        for i, k in enumerate(roots):
            assert val(k, p) == (h if i in sites else 0)
        for i in sites:
            c[i] //= p**h
        assert a.denominator % p
    delta = x - total(roots)
    charge = observed = 1
    wrong = []
    for p, (h, *sites) in rows.items():
        target = char(a, p, 4) if p in pins else char(2, p)
        charge *= (target * char(prod(c[i] for i in sites), p))**h
        u = prod(roots[i] // p**h for i in sites)
        if p in pins:
            u *= B // p**h
        s = target * char(u, p)
        observed *= s**h
        if s < 0:
            wrong.append(p)
            assert val(delta.denominator, p) == 2*h
    assert observed == charge
    return charge, wrong, delta


def packet_roots(d, edges, labels):
    roots = list(d)
    for (i, j), p in zip(edges, labels):
        roots[i] *= p
        roots[j] *= p
    return roots


def family():
    tests = neg = 0
    for edges in ([(0, 1), (1, 2), (2, 3)], [(0, 1), (0, 2), (0, 3)],
                  [(0, 1), (1, 2), (0, 2)], [(0, 1), (2, 3), (3, 4)]):
        n = max(max(e) for e in edges) + 1
        for ps in combinations([13, 17, 29, 37, 41, 53, 61, 73, 89], 3):
            for hs in ((1, 1, 1), (2, 1, 3)):
                for extra in (1, 6):
                    d = [5] + [1]*(n-1)
                    d[-1] *= extra
                    ks = packet_roots(d, edges, [p**h for p, h in zip(ps, hs)])
                    pairs = {p: (h, *e) for p, h, e in zip(ps, hs, edges)}
                    for a in (1, 4):
                        sign, bad, _ = check(F(a, 25), ks, {5: (1, 0)}, pairs)
                        for cut_at in range(1, n):
                            new_pins, new_pairs = {}, {}
                            for p, (h, *sites) in {**pairs, 5: (1, 0)}.items():
                                left = tuple(i-cut_at for i in sites if i >= cut_at)
                                if left:
                                    dst = new_pins if len(left) == 1 else new_pairs
                                    dst[p] = (h, *left)
                            _, later, _ = check(F(a, 25)-total(ks[:cut_at]),
                                                ks[cut_at:], new_pins, new_pairs)
                            assert set(later) == set(bad) & (new_pins.keys() | new_pairs.keys())
                        if sign < 0:
                            assert bad
                            neg += 1
                        tests += 1
    assert tests == 2688 and neg == tests//2
    print("packet identities:", tests, "negative:", neg)


def crt(x, m, y, n):
    return (x + m*((y-x)*pow(m, -1, n) % n)) % (m*n)


def sqrt_minus(p):
    for a in range(2, p):
        z = pow(a, (p-1)//4, p)
        if z*z % p == p-1:
            z = (z - (z*z+1)*pow(2*z, -1, p*p)) % (p*p)
            assert (z*z+1) % (p*p) == 0
            return z
    raise AssertionError("no square root")


def progress(r, m, floor):
    k = r + m*max(0, (floor-r)//m + 1)
    while not prime(k):
        k += m
    return k


def row_residue(p, left, loss):
    z = left*sqrt_minus(p) % (p*p)
    return (z, (z+p) % (p*p), 1 if (left*left+1) % p else 2)[loss]


def spectrum():
    # [EXACT COMPUTATION] A fixed path: 5p, pq, q. Both variable primes are 5 mod 8.
    x = F(4, 25)
    got = {}
    for loss in product(range(3), repeat=2):
        if 2 not in loss:
            continue
        if loss[1] == 2:
            p = 13
            z = row_residue(p, 5, loss[0])
            q = progress(crt(z, p*p, 5, 8), 8*p*p, p+1)
        else:
            q = 13
            z = row_residue(q, 1, loss[1])
            p = progress(crt(z, q*q, 13, 200), 200*q*q, q+5)
        assert p % 8 == q % 8 == 5 and (4*p*p-1) % 25 == 0
        ks = [5*p, p*q, q]
        sign, _, delta = check(x, ks, {5: (1, 0)}, {p: (1, 0, 1), q: (1, 1, 2)})
        assert sign == -1 and delta.denominator == p**loss[0]*q**loss[1]
        got[loss] = (p, q)
    assert len(got) == 5
    print("exact two-edge loss profiles:", got)
    # [EXACT COMPUTATION] Three edges; middle last in construction order.
    for l, r in product(range(3), repeat=2):
        p, t = 13, 29
        z = crt(row_residue(p, 5, l), p*p, row_residue(t, 1, r), t*t)
        q = progress(crt(z, p*p*t*t, 1, 8), 8*p*p*t*t, p+t)
        ks = [5*p, p*q, q*t, t]
        s, _, delta = check(x, ks, {5: (1, 0)},
                            {p: (1, 0, 1), q: (1, 1, 2), t: (1, 2, 3)})
        assert s == -1 and delta.denominator == p**l*q*q*t**r
    print("three-edge simultaneous two-sided CRT profiles: 9")


def projection():
    # [EXACT COMPUTATION] Independent enumeration of all inter-edge sign tables.
    count = 0
    for n in range(2, 6):
        edges = list(combinations(range(n), 2))
        for mask in range(1, 1 << len(edges)):
            es = [e for j, e in enumerate(edges) if mask >> j & 1]
            joins = [(i, j) for i, j in combinations(range(len(es)), 2)
                     if set(es[i]) & set(es[j])]
            span = {0}
            for i, j in joins:
                span |= {v ^ (1 << i) ^ (1 << j) for v in span}
            blocks = [{i} for i in range(len(es))]
            for i, j in joins:
                a, b = (next(g for g in blocks if k in g) for k in (i, j))
                if a != b:
                    blocks.remove(b)
                    a.update(b)
            assert len(span) == 1 << (len(es)-len(blocks))
            assert all(all(sum(v >> i & 1 for i in g) % 2 == 0 for g in blocks)
                       for v in span)
            count += 1
    assert count == 1094
    print("labelled graphs, 2..5 vertices:", count)


def boundaries():
    x = F(2, 41**2)
    ks, states = greedy(x, 3)
    assert ks == [29, 1189] and states[-1] == 0
    pins, pairs = {41: (1, 1)}, {29: (1, 0, 1)}
    assert check(x, ks, pins, pairs) == (1, [], 0)
    assert check(F(10, 41**2), ks, pins, pairs)[0] == -1
    # [EXACT COMPUTATION] Erasing the cofactor 41 would give the wrong sign.
    assert check(x, ks, {}, pairs)[0] == 1 and char(2, 29) == -1
    # [EXACT COMPUTATION] Balanced, even all row signs correct, no full lift here.
    s, bad, d = check(F(4, 25), [65, 13], {5: (1, 0)}, {13: (1, 0, 1)})
    assert s == 1 and not bad and d.denominator == 13
    # [EXACT COMPUTATION] Repeated prime at a third site changes the local test.
    triple = next(c for c in range(3, 49) if c % 7 and
                  (1 + pow(2, -2, 49) + pow(c, -2, 49)) % 49 == 0)
    assert total([7, 14, 7*triple]).denominator % 7
    print("terminal square:", ks, states, "inert triple:", [7, 14, 7*triple])
    ks, states = greedy(F(1, 2), 10)
    assert len(ks) == 10 and states[-1] > 0
    for i, k in enumerate(ks):
        if k >= 4 and k-1 not in ks[:i]:
            assert 0 < states[i+1] < F(1, k*k)
            assert states[i+1].denominator > k*k
    print("1/2: first roots", ks[:6], "positive steps:", len(ks))


def cut():
    ks, rs = greedy(F(2, 289), 4)
    assert ks == [13, 32, 194, 2856] and rs[-1] == F(12143, 207523155280896)
    r = rs[-1]
    assert mod(13**2*r, 13) == 12 and char(13**2*r, 13, 4) == -1
    assert mod(17**2*r, 17) == 6 and char(17**2*r, 17) == -1
    assert all((6*j*j-1) % 17 for j in range(17))
    print("2/289 cut:", ks, r, "13: negative quartic; 17: nonsquare")


def shadows():
    x = F(2, 5)
    assert greedy(x, 3, False)[0] == [3, 15]
    for m in (1, 7, 35, 385):
        h = 1+30*m
        y = F(1, 3)+F(1, 15*h*h)
        k, states = greedy(y, 3, False)
        assert k == [3, 15*h*h] and states[-1] == 0
        for a, b in zip((x, F(1, 15)), states):
            assert b.denominator == a.denominator*h*h
            assert (a.numerator-b.numerator) % m == 0
        j = (x-y)*h*h/m
        assert j.denominator == 1 and gcd(j.numerator, h) == 1
    print("odd shadows: 4, last denominator:", y.denominator)
    x = F(1, 9)+F(1, 169)
    assert greedy(x, 3)[0] == [3, 13]
    p, q = 677, 136696793
    assert prime(p) and prime(q) and (p*p-1) % 169 == (q*q+169) % (p*p) == 0
    z = crt(p*sqrt_minus(q) % (q*q), q*q, 1, 56)
    assert (z*z+p*p) % (q*q) == 0 and z % 56 == 1
    v = z+112*q*q
    assert gcd(v, 39) == 3
    assert total([3, 13*p, p*q, q*v]).denominator != x.denominator*v*v
    for j in (0, 1, 3):
        u = z+56*q*q*j
        assert gcd(u, 39*p*q) == 1
        ks = [3, 13*p, p*q, q*u]
        y = total(ks)
        assert 0 < y < x and greedy(y, 5)[0] == ks and greedy(y, 5)[1][-1] == 0
        delta = (x-y)*u*u
        assert delta.denominator == 1 and delta.numerator % 7 == 0
        assert gcd(delta.numerator, u) == 1
        assert y.denominator == x.denominator*u*u
        assert (y.numerator-x.numerator) % 7 == 0
        assert check(F(1, 169), ks[1:], {13: (1, 0)},
                     {p: (1, 0, 1), q: (1, 1, 2)}) == (1, [], x-y)
        assert char(2, p)*char(2, q) == char(u, q) == -1
    print("square shadows: 3, first escape factor:", z)


if __name__ == "__main__":
    family()
    spectrum()
    projection()
    boundaries()
    cut()
    shadows()
    print("[EXACT COMPUTATION] All finite checks passed.")
