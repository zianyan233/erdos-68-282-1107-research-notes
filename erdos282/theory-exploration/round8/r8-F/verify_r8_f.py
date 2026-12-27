# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite identities for R8-F. No floating point, file I/O or third-party modules."""
from collections import Counter
from fractions import Fraction
from itertools import product


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length() - 1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def parity(x):
    return bin(x).count("1") % 2


def walsh(v):
    s = 1
    while s < len(v):
        for j in range(0, len(v), 2*s):
            for i in range(j, j+s):
                a, b = v[i], v[i+s]
                v[i], v[i+s] = a+b, a-b
        s *= 2


def triangular(n, gates, reads, mode):
    # mode 0: persistent diagonal gate; 1: entry tXY; 2: also t*b*X_tail.
    m = 1 << n
    top = m >> 1

    def form(x, y):
        out = 0
        for i in range(n):
            if (x & y & gates) >> i & 1:
                out ^= m - (2 << i)
            if mode and y >> i & 1:
                out ^= x << (i+1)
            if mode == 2 and (y & gates) >> i & 1:
                out ^= x & -(2 << i)
        return out & (m-1)

    w = [1 << (n - bin(reads).count("1")) for _ in range(m)]
    for z in range(m):
        for i in range(n):
            if reads >> i & 1 and not z >> i & 1:
                w[z] *= 3
    v = [0] * (m**3)
    for x, y in product(range(m), repeat=2):
        b = form(x, y)
        for z in range(m):
            v[x + m*y + m*m*(b ^ z)] += w[z]
    walsh(v)
    assert v[0] == 16**n
    actual = max(abs(c) for i, c in enumerate(v)
                 if i & (top * (1+m+m*m)))
    assert not any(c for i, c in enumerate(v)
                   if i & (top * (1+m)) and not (i & (top*m*m)))
    costs = []
    for h in range(top, m):
        if h & ~reads:
            continue
        rows = [sum(parity(h & form(1 << i, 1 << j)) << j
                    for j in range(n)) for i in range(n)]
        costs.append(bin(h).count("1") + rank(rows))
    cost = min(costs, default=None)
    assert Fraction(actual, v[0]) == (Fraction(1, 2**cost) if costs else 0)
    if mode == 0 and reads & top:
        j = (reads ^ top).bit_length()-1
        whole = 1 + bin(gates & (top-1)).count("1")
        local = 2 + bin(gates & (top-1) & -(1 << max(0, j))).count("1")
        assert cost == (whole if j == -1 else min(whole, local))
    if mode == 1 and not gates and reads & top:
        assert cost == n
    return cost


def check_a():
    cases = 0
    for n in range(1, 5):
        for g, r in product(range(1 << n), repeat=2):
            triangular(n, g, r, 0)
            cases += 1
        for g in {0, 1, (1 << n)-1}:
            for r in range(1 << n):
                for mode in (1, 2):
                    triangular(n, g, r, mode)
                    cases += 1
    print("A: exact Walsh/rank shells", cases)


def mul(a, b, p, n):
    c = [0]*n
    for i, x in enumerate(a[:n]):
        for j, y in enumerate(b[:n-i]):
            c[i+j] = (c[i+j]+x*y) % p
    return c


def compose(poly, x, p, n):
    z = [0]*n
    for a in reversed(poly):
        z = mul(z, x, p, n)
        z[0] = (z[0]+a) % p
    return z


def germ(poly, b, p, n):
    x = [b]+[0]*(n-1)
    assert compose(poly, x, p, n)[0] == 0
    for j in range(1, n):
        good = []
        for a in range(p):
            x[j] = a
            if compose(poly, x, p, n)[j] == int(j == 1):
                good.append(a)
        assert len(good) == 1
        x[j] = good[0]
    assert compose(poly, x, p, n) == [0, 1]+[0]*(n-2)
    return x


def check_tame():
    # G = x^4 - 2x^3 + x over F_3, G'' = 0. Compare the two
    # normalized inverse derivatives after Z -> -Z at infinity.
    p = 3
    poly = [0, 1, 0, -2, 1]
    orders = []
    for b in (0, 1):
        x = germ(poly, b, p, 18)
        deriv = [j*x[j] % p for j in range(1, len(x))]
        assert all(not (i*a % p) for i, a in enumerate(deriv))
        orders.append(next(i for i, a in enumerate(deriv) if i % 2 and a))
    assert orders == [3, 3]
    print("B: zero second derivative, odd inverse-jet orders", orders)


def check_wild():
    # R = Z_3[pi]/(pi^e-3,pi^n) for e=1,2, or F_3[pi]/pi^n for e=0.
    # Exact multiplication by reduction of integer coefficient lists.
    witnesses = []
    for e in (0, 1, 2):
        n = 6

        def norm(a):
            a = list(a[:n])+[0]*(n+e)
            for i in range(n):
                carry, a[i] = divmod(a[i], 3)
                if e:
                    a[i+e] += carry
            return tuple(a[:n])

        def add(a, b):
            return norm([i+j for i, j in zip(a, b)])

        def times(a, b):
            v = [0]*n
            for i in range(n):
                for j in range(n-i):
                    v[i+j] += a[i]*b[j]
            return norm(v)

        def scalar(k, a):
            return norm([k*x for x in a])

        zero, one = norm([0]), norm([1])
        pi = norm([0, 1])
        roots = {}
        for x in product(range(3), repeat=n):
            y = add(times(times(x, x), x), scalar(-1, x))
            assert (x[0], y) not in roots
            roots[x[0], y] = x

        def path(b, z):
            # Shared guard of length e+1, then the compared branch.
            d = one
            for r in [b]+[0]*(e+1):
                z = roots[r, times(pi, z)]
                d = times(d, add(scalar(3, times(z, z)), scalar(-1, one)))
            return d  # reciprocal normalized derivative

        diff = add(times(path(1, one), path(0, zero)),
                   scalar(-1, times(path(1, zero), path(0, one))))
        order = next((i for i, a in enumerate(diff) if a), None)
        assert order == (e+1 if e else None)
        witnesses.append(order)
    print("B: W guard cross-products (equal char, e=1, e=2)", witnesses)


def check_seed():
    # Four binary transitions; the first seed can expose a constant pair,
    # the second seed is a forced buffer on success. Check the *unconditioned*
    # marginal and the effect of erasing the future diagonal constraint.
    const0, const1, copy, flip = (0, 0), (1, 1), (0, 1), (1, 0)
    maps = (const0, const1, copy, flip)
    atoms = list(product(maps, repeat=2))

    def paired():
        for a in atoms:
            ys = [(b, const0) for b in (const0, const1)] if (
                a[0] in (const0, const1) and a[1] == const0) else [a]
            for b in ys:
                yield a, b, Fraction(1, 16*len(ys))

    def run(seeds, state=0):
        out = []
        for f in seeds:
            state = f[state]
            out.append(state)
        return tuple(out)

    marginal, dropped, kept = Counter(), Counter(), Counter()
    for (a, b, p), (c, d, q) in product(paired(), repeat=2):
        x = run(a+c)
        marginal[x] += p*q
        if a != b:
            dropped[x[2:]] += p*q
            if c == d:
                kept[x[2:]] += p*q
    assert marginal == Counter({x: Fraction(1, 16) for x in product(range(2), repeat=4)})
    assert all(kept[x] <= dropped[x] == Fraction(1, 64) for x in dropped)
    assert sum(kept.values()) < sum(dropped.values())
    print("B: seed erasure, retained vs free mass", sum(kept.values()), sum(dropped.values()))


def check_moments():
    # Full-span, non-product next digits. The previous letter selects
    # a shear. Compute r-sum coincidences by exact additive convolution.
    depth = 4
    alphabet = ((0, 0), (1, 0), (0, 1))
    size = 3**depth
    cases = []
    for e in (0, 1, 2):
        def add(i, j):
            carry = [0]*(depth+e)
            value = 0
            for k in range(depth):
                c, digit = divmod(i % 3+j % 3+carry[k], 3)
                value += digit*3**k
                if e:
                    carry[k+e] += c
                i //= 3
                j //= 3
            return value

        plus = [[add(i, j) for j in range(size)] for i in range(size)]
        assert plus[1][2] == (3**e if e else 0)
        atoms = []
        for word in product(range(3), repeat=depth):
            x = y = prev = 0
            for k, i in enumerate(word):
                a, b = alphabet[i]
                x += 3**k*((a+prev*b) % 3)
                y += 3**k*b
                prev = i
            atoms.append((x, y))
        assert len(set(atoms)) == size
        hist = Counter({(0, 0): 1})
        for r in range(1, 4):
            out = Counter()
            for (x, y), weight in hist.items():
                for a, b in atoms:
                    out[plus[x][a], plus[y][b]] += weight
            hist = out
            mass = size**r
            assert sum(hist.values()) == mass
            moment = Fraction(size**2*sum(v*v for v in hist.values()), mass**2)
            # A nontrivial residue functional on a triangle is either
            # uniform or has multiplicities 2,1: squared modulus <= 1/3.
            assert moment <= (1+Fraction(8, 3**r))**depth
            cases.append(moment)
    assert len(set(cases[2::3])) > 1
    print("B: spanning-tree moments", len(cases), "r=3", *(str(v) for v in cases[2::3]))


def check_cubic():
    p = 17
    B = ((1, 1), (1, 2))
    digits = [(0, 1), (1, 0), (-1, -1)]
    assert (digits[1][0]-digits[0][0])*(digits[2][1]-digits[0][1]) - (
        digits[1][1]-digits[0][1])*(digits[2][0]-digits[0][0]) == -3
    assert all((i*i-3*i+1) % p for i in range(p))
    jets = {}
    for r in (-1, 0, 1):
        _, u, v = germ([0, -1, 0, 1], r % p, p, 3)
        jets[r] = (u, 2*v % p)
        assert u*(3*r*r-1) % p == 1 and (2*v+6*r*u**3) % p == 0

    def row(h, a, k):
        return tuple(sum(h[i]*jets[a[i]][k]*B[i][j] for i in range(2)) % p
                     for j in range(2))

    def linear(h, a):
        return tuple(sum(h[i]*jets[a[i]][1]*B[i][j]*B[i][l] for i in range(2)) % p
                     for j, l in product(range(2), repeat=2))

    hs = [h for h in product(range(p), repeat=2) if any(h)]
    matched = 0
    for h, k in product(hs, repeat=2):
        if row(h, digits[0], 0) == row(k, digits[1], 0):
            matched += 1
            assert linear(h, digits[0]) != linear(k, digits[1])
    assert matched == len(hs)
    print("C: cubic row pairs", len(hs)**2, "constant matches split by linear jet", matched)


def qm(a, b):
    x, y, z, w = a
    r, s, t, u = b
    return (x*r-y*s-z*t-w*u, x*s+y*r+z*u-w*t,
            x*t+z*r+w*s-y*u, x*u+w*r+y*t-z*s)


def check_products():
    gens = [(1, 2, 0, 0), (1, 0, 2, 0), (1, 0, 0, 2)]
    words = [(1, 0, 0, 0)]
    count, highest = 0, 0
    for a in range(1, 7):
        words = [qm(g, x) for x in words for g in gens]
        assert len(set(words)) == 3**a
        assert all(sum(i*i for i in x) == 5**a and any(i % 5 for i in x) for x in words)
        for j, x in enumerate(words):
            for y in words[:j]:
                norm = sum((s-t)**2 for s, t in zip(x, y))
                assert 0 < norm <= 4*5**a < 17**(a+1)
                v = 0
                while norm % 17 == 0:
                    v += 1
                    norm //= 17
                assert v < a+1
                highest = max(highest, v)
                count += 1
    print("C: quaternion same-length pairs", count, "max v17(det)", highest)


def check_rotations():
    p = 19
    ident = (1, 0, 0, 1)
    rot = (0, -1, 1, 0)
    neg = (-1, 0, 0, -1)
    maps = [ident, rot, neg]
    digits = [(0, 0), (1, 1), (2, 3)]
    for m, l in product(maps, repeat=2):
        if m != l:
            a, b, c, d = (i-j for i, j in zip(m, l))
            assert (a*d-b*c) % p
    states = {(0, 0)}
    for n in range(1, 9):
        states = {(u+p*(a*x+b*y), v+p*(c*x+d*y))
                  for (a, b, c, d), (u, v) in zip(maps, digits) for x, y in states}
        assert len(states) == 3**n
        assert max(abs(i) for x in states for i in x) <= 3*(p**n-1)//(p-1)
    print("C: finite rotations, no-wrap centers at depth 8", len(states))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization; assertions are required.")
    check_a()
    check_tame()
    check_wild()
    check_seed()
    check_moments()
    check_cubic()
    check_products()
    check_rotations()
