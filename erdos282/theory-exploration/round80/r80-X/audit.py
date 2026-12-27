# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact finite identity tests only. Run with python3 -B audit.py."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import ceil, comb, factorial, floor, isqrt

if not __debug__:
    raise RuntimeError("requires assertions")


def distinct_identity(k, x):
    # The Fourier coefficient at each moment vector is compared separately.
    vals = range(1, x + 1)
    lhs = Counter(tuple(sum(v**j for v in t) for j in range(1, k + 1))
                  for t in permutations(vals, k))
    rhs = Counter()
    for perm in permutations(range(k)):
        todo, cycles = set(range(k)), []
        while todo:
            i, m = next(iter(todo)), 0
            while i in todo:
                todo.remove(i)
                i, m = perm[i], m + 1
            cycles.append(m)
        sign = (-1)**(k - len(cycles))
        for t in product(vals, repeat=len(cycles)):
            moment = tuple(sum(m * v**j for m, v in zip(cycles, t))
                           for j in range(1, k + 1))
            rhs[moment] += sign
    assert all(v == lhs[key] for key, v in rhs.items())
    assert all(v == rhs[key] for key, v in lhs.items())
    return sum(lhs.values())


def lift_fibers(k, p):
    # Exhaust residues with distinct coordinates mod p; count exact fiber sizes.
    moduli = [p**i for i in range(1, k + 1)]
    powers = [tuple(n**j % mod for j, mod in enumerate(moduli, start=1))
              for n in range(p**k)]
    counts = Counter()
    for r in permutations(range(p), k):
        for y in product(*(range(v, p**k, p) for v in r)):
            cols = zip(*(powers[v] for v in y))
            counts[tuple(sum(col) % m for col, m in zip(cols, moduli))] += 1
    assert set(counts.values()) == {factorial(k) * p**(k * (k - 1) // 2)}
    return len(counts), sum(counts.values())


def centered(x):
    return x - floor(x + F(1, 2))


def shift_test():
    # Exact toy polynomials in u=(w-a)/h. The top coefficient models
    # R^(-1/2) with R=10^180; lower coefficients have the chosen residues.
    length, rows, edge = 4000, 0, 0
    for d, s, h, near in product((1, 2, 4, 6), (1, 3, 11), (1, 3, 7), (0, 1)):
        delta = F(1, 2**s)
        theta = delta * (2 - F(1, 10**10) if near else 1)
        y = 10**(180 * d + 90)
        integer = [y] + [(i + 2)**4 for i in range(1, d + 1)] + [0]
        residual = [-theta, -3 * delta / (2 * length)]
        residual += [(-1)**i * delta / length**(2*i) for i in range(2, d+1)]
        residual += [F(h**(d+1), 10**90)]
        x = [i + v for i, v in zip(integer, residual)]
        for j in range(1, length // 200 + 1):
            # Recover the integer polynomial from translated Taylor data.
            translate = [sum(comb(l, i) * x[l] * (-j)**(l-i)
                             for l in range(i, d+2)) for i in range(d+1)]
            c = [centered(v) for v in translate[1:]]
            assert -3*delta/length <= c[0] <= -delta/(2*length)
            assert all(abs(c[i-1]) <= 2*delta / length**(2*i)
                       for i in range(2, d+1))
            p = [ceil(translate[0])] + [int(v-r) for v, r in zip(translate[1:], c)]
            assert F(9, 10)*delta <= p[0]-translate[0] < theta
            assert sum(v*j**i for i, v in enumerate(p)) == y
            xx = x[0]
            # Square of the exact coordinate (4) equals reciprocal residual.
            scaled = xx**3 * (1 + theta/xx)**2 / (theta * (2 + theta/xx))
            assert scaled == 1 / (1/xx**2 - F(1, y**2))
            rows += 1
            edge += near and s == 1
    return rows, edge


def cube_root(v):
    lo, hi = 0, 1
    while hi**3 <= v:
        hi *= 2
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m**3 <= v:
            lo = m
        else:
            hi = m
    return lo


def root(v):
    return 1 + isqrt((v.denominator - 1) // v.numerator)


def grid_test():
    # Starts below 0.63 or their translates lie in the original windows.
    q = 10**12 + 39
    z = 15
    assert z**10 <= q < (z+1)**10
    counts = Counter()
    for i in range(1, 6301):
        a = i*q // 10000
        v = F(a, q)
        took = []
        for n in range(2, z+1):
            if v >= F(1, n*n):
                v -= F(1, n*n)
                took.append(n)
        if set(range(5, z+1)).issubset(took):
            counts["initial run"] += 1
            continue
        if not v:
            counts["early"] += 1
            continue
        n = root(v)
        assert n > z
        if n**5 > q:
            counts["overshoot"] += 1
            continue
        m = 1 << (isqrt(v.denominator // v.numerator).bit_length()-1)
        assert F(1, 4*m*m) < v <= F(1, m*m)
        step = cube_root(q**3 // m**8)
        assert step**3 * m**8 <= q**3 < (step+1)**3 * m**8
        assert (2*step)**3*m**8 > q**3
        b = F(a, q) - v
        a0, w = a % step, a // step
        assert F(a0+step*w, q)-b == v
        v -= F(1, n*n)
        if v:
            n1 = root(v)
            assert 4*n1*n1 > n**3
            assert n1 > n
        counts["band"] += 1
    assert sum(counts.values()) == 6300 and counts["band"] > 0
    return sorted(counts.items())


if __name__ == "__main__":
    print("permutation identity, distinct masses", [distinct_identity(k, 5) for k in range(1, 6)])
    for k, p in [(2, 3), (3, 5)]:
        print("power-sum fibers, tuples", k, p, lift_fibers(k, p))
    print("shifted exact polynomial rows, near-one rows", shift_test())
    print("distinct-rule sample", grid_test())
    print("PASS: finite identities only; no infinite survival certificate")

