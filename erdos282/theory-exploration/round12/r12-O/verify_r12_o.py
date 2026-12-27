# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite controls for R12-O. Run with python3 -B, not -O."""
from fractions import Fraction as Q
from math import gcd, lcm, isqrt

if not __debug__:
    raise RuntimeError("verification requires assertions")

O = (8, 11, 16, 13, 16, 11, 8, 13)
S = (2, 11, 13)
SEED = 24292165005
PILOTS = (197, 8941, 36469)
CHART = {(11, 2): (4, 5), (11, 6): (1, 3, 6, 8),
         (13, 0): (4, 11), (13, 4): (6, 9)}


def v(n, p):
    assert n
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def vp(z, p):
    return v(z.numerator, p) - v(z.denominator, p)


def stripped(z):
    u = z.numerator
    for p in S:
        u //= p ** v(u, p)
    return u


def row(i):
    return O[i % 8], O[(i + 1) % 8]


def parabolic():
    c = sum(Q(*row(i)) for i in range(8))
    assert c == Q(2439, 286) and 2439 == 9*271
    def lap(x, start, mod):
        for i in range(start, start+8):
            a, r = row(i)
            x = x*(x+r)*pow(a, -1, mod) % mod
        return x

    checks = 0
    for p in (5, 7, 17, 19):
        for f in (1, 2, 3):
            mod = p**(2*f+4)
            for start in range(8):
                for u in (1, 2, p-1):
                    X = B = u*p**f
                    for s in range(1, p*p+1):
                        X = lap(X, start, mod)
                        assert v(X-B, p) == 2*f+v(s, p)
                        if s == 1:
                            assert (286*O[start]*(X-B)-2439*B*B) % p**(3*f) == 0
                        checks += 1
    orders = [v(lap(9, j, 3**12)-9, 3) for j in (0, 1)]
    assert orders == [7, 8]
    exceptions = {}
    for u in range(1, 271):
        B = 271*u
        order = v(lap(B, 0, 271**6)-B, 271)
        if order != 3:
            exceptions[u] = order
    assert exceptions == {31: 4}
    print("excluded laps: v3(f=2)", orders, "v271(f=1) exceptions", exceptions)
    print("exterior lap displacement checks:", checks)


def charts():
    for (p, i), expected in CHART.items():
        simple, other = [], []
        for x in range(1, p):
            y, good = x, True
            for j in range(i, i + 4):
                a, r = row(j)
                good &= (2*y + r) % p != 0
                if j == i + 3:
                    if y and (y+r) % p == 0:
                        (simple if good else other).append(x)
                else:
                    y = y*(y+r)*pow(a, -1, p) % p
        assert tuple(simple) == expected
        assert other == ([10] if (p, i) == (11, 6) else [])
        for x in simple + other:
            outputs = set()
            for y in range(x, p*p, p):
                for j in range(i, i + 3):
                    a, r = row(j)
                    y = y*(y+r)*pow(a, -1, p*p) % (p*p)
                a, r = row(i+3)
                assert a == p and (y+r) % p == 0
                outputs.add(y*(y+r)//a % p)
            assert outputs == (set(range(p)) if x in simple else {7})
    entrances = []
    for x in range(1, 11):
        y = x*(x+11)*pow(8, -1, 11) % 11
        if (y+16) % 11 == 0:
            assert y == 6 and (2*x+11)*(2*y+16) % 11
            entrances.append(x)
    assert entrances == [2, 9]
    print("simple 11-entrances:", entrances, "-> 6")
    for j in (1, 3, 5, 7):
        a, R = row(j)
        c = row(j+1)[1]
        roots = [x for x in range(1, R, 2)
                 if (x*(x+R) - a*(R-c)) % (2*R) == 0]
        assert roots == ([7, 9] if R == 16 else [1, 7])
        if R == 16:
            for u in range(1, 16, 2):
                t = u*(u+4)*pow(a, -1, 8) % 8
                assert t*c % 8 == 3
    for x in range(3, 128, 8):
        assert (x*(x+16)+13*11) % 16 != 0  # phase 3
        assert (x*(x+8)+11*13) % 16 == 0   # phase 5
    print("charts: four odd blocks, singular 10 -> 7, four dyadic pairs")


def scanner_and_transport():
    # K=4/3; the stencil contains the divisors m/2^s, 0<=s<=10.
    # Check the associated binary interval contraction by exact enumeration.
    for t in range(2**12):
        if all((t << s) % 4096 <= 1024 for s in range(11)):
            assert t <= 1
    for n in range(1, 101):
        m = 6**n
        z = sum(6**(t*t) for t in range(isqrt(n-1)+1))
        assert 5*z < m and 4*m < 5*(m-z)
    b, cuts = SEED, []
    for i in range(11):
        a, r = row(i)
        n = (b+a-1)//a
        n += 1 - n % 2
        assert a*n-b == r and gcd(r, b*n) == 1
        assert gcd(b*n, 286) == 1
        cuts.append(b)
        b *= n
    checks = 0
    expected_bad = {11: [38, 31, 18, 7, 1] + [0]*10,
                    13: [35, 24, 12, 3] + [0]*11}
    failures = {}
    for C in (14, 20):
        for q in (11, 13):
            last = None
            for i, b in enumerate(cuts[:7]):
                a, r = row(i)
                lo = C << i
                m = (2*q)**lo
                u = b-3*a-1
                assert 0 < 4096*u < m
                w = m
                for n in range(lo, 2*lo+1):
                    bad = 0
                    for t in range(11):
                        base = w // q**t
                        for s in range(11):
                            modulus = base >> s
                            bad += 4*(u % modulus) > modulus
                            checks += 1
                    if C == 14 and i == 0:
                        assert bad == expected_bad[q][n-lo]
                        if n == lo:
                            failures[q] = bad
                    else:
                        assert bad == 0, (C, q, i, n, bad)
                    w *= 2*q
                if last is not None:
                    x, A, R, M = last
                    assert M*M == m and x*(x+R) == A*b
                last = b, a, r, m
    assert failures == {11: 38, 13: 35}
    print("2D violations at C=14, i=0, n=14:", failures)
    ledger = 0
    for i in range(8, 11):
        for j in range(i-8, -1, -8):
            B, X = cuts[j], cuts[i]
            assert (X-B) % (B*B) == 0
            for d in (0, 1, -1, B, 2*B, -B*B, 286*B):
                w = X-B-d
                G = gcd(B*B, d)
                for q in (11, 13):
                    m = 2**v(w, 2)*q**v(w, q)
                    assert gcd(G, m) == 1 and w % (G*m) == 0
                    assert G*m <= abs(w) <= X+B+abs(d)
                    ledger += 1
    print("scanner (C,q,i,n,s,t) checks:", checks, "shift/content ledgers:", ledger)


def comparisons():
    cases = 0
    states = {p: set() for p in S}
    for z0 in [Q(i) for i in range(25, 105)] + [Q(1001, 2), Q(340, 11),
                                                  Q(399, 13), Q(22881, 286)]:
        z = z0
        for j in range(8):
            a, r = row(j)
            n = (z+r)/a
            zz = z*n
            B, N = stripped(z), stripped(n)
            assert stripped(zz) == B*N
            correction = Q(1)
            for p in S:
                w, t = vp(z, p), vp(zz, p)
                states[p].add((w > 0)-(w < 0))
                if w < 0:
                    assert t == 2*w-v(a, p)
                elif p != 2 and w > 0:
                    assert t >= w + int(r == p) - int(a == p)
                elif p == 2 and j % 2 and w > 0:
                    e = v(r, 2)
                    u = zz*(zz+row(j+1)[1])/r
                    if w == e:
                        assert vp(u, 2) > w
                    else:
                        assert vp(u, 2) == w+min(w, e)-e
                correction *= Q(p)**(2*w-t)
            assert Q(a*N, B) == (1+r/z)*correction
            z = zz
            cases += 1
    assert all(c == {-1, 0, 1} for c in states.values())
    # All formal products of regime representatives; not reachability.
    count = 0
    for d in ("U", "N", 5, 6, 7):
        for l in ("U", "N", 1, 2, 3):
            for t in ("U", "N", 1, 2, 3):
                mult = []
                for j in range(8):
                    a, r = row(j)
                    value = 1
                    for p, label in zip(S, (d, l, t)):
                        e = (0 if label == "U" else v(a, p) if label == "N"
                             else label+2*v(a, p)-v(r, p))
                        assert e >= 0
                        value *= p**e
                    mult.append(value)
                if (d, l, t) != ("U",)*3:
                    assert max(mult[1:4]) >= 11
                else:
                    assert set(mult) == {1}
                count += 1
    print("comparison rows:", cases, "formal regime products:", count)


def high_heads():
    # (2,3) exponents at even phases, (O_phase,17) at odd phases.
    circle = [(3, 780), (25, 282), (1144, 60), (81, 230),
              (1144, 60), (25, 282), (3, 780), (81, 230)]
    climb = [(4503, 240), (1, 1194), (4504, 240), (801, 470),
             (3364, 960), (193, 1032), (3603, 810), (901, 380),
             (2463, 1530), (853, 474), (2464, 1530), (1001, 290),
             (3844, 660), (1357, 48), (4083, 510), (361, 870)]
    for data, closed in ((circle, True), (climb, False)):
        A = [(2**x * 3**y if not i%2 else O[i%8]**x * 17**y)
             for i, (x, y) in enumerate(data)]
        for i, a in enumerate(A):
            assert a >= 43 and (a-O[i%8]) % 143 == 0
            if closed:
                assert 2**1239 <= a < 2**1240
            else:
                assert 3**i * 2**4883 <= a*2**i
                assert 3*a*2**i < 4*3**i * 2**4883
            if i % 2:
                assert a % 8 == O[i%8] % 8
            if not closed and i == len(A)-1:
                break
            b, c = A[(i+1) % len(A)], A[(i+2) % len(A)]
            assert gcd(a, b) == 1 and b < 2*a
            if not closed and i+2 == len(A):
                continue
            p = 17 if i % 2 == 0 else 3
            assert b % p == 0 and pow(-a*c, (p-1)//2, p) == 1
            if i % 2:
                assert b % 8 == 0 and (a*c+1) % 8 == 0
        print("high", "loop" if closed else "rise", len(A),
              "bit range:", min(A).bit_length(), max(A).bit_length())
    def lift_block(p, h, heads, root):
        # All but the last row have unit denominators.
        power = p**h
        B, c = heads[-2:]
        assert v(B, p) == h

        def prefix(x, m):
            for a, r in zip(heads[:-2], heads[1:]):
                x = x*(x+r)*pow(a, -1, m) % m
            return x

        if p != 2:
            assert (prefix(root, p)+c) % p == 0
            m = p
            while m < power:
                root, = (x for x in range(root, m*p, m)
                         if (prefix(x, m*p)+c) % (m*p) == 0)
                m *= p
            step, out = power, p**2
        else:
            out = 32
            if len(heads) == 2:
                root, step = (B-c) % (2*power), 2*power
            else:
                a = heads[0]
                assert (1+a*c) % 8 == 0
                for j in range(3, h+1):
                    root, = (x for x in (root, root+2**(j-1))
                             if (x*x+a*c) % 2**(j+1) == 0)
                step = power
        expected = range(1, out, 2) if p == 2 else range(out)
        images = set()
        for t in range(len(expected)):
            y = prefix(root+step*t, power*out)
            assert (y+c) % power == 0
            images.add(y*((y+c)//power)*pow(B//power, -1, out) % out)
        assert images == set(expected)

    for (p, start), roots in CHART.items():
        for h in (1, 3, 5):
            heads = [O[j % 8] for j in range(start, start+5)]
            heads[-2] = p**h * 17**2
            for root in roots:
                lift_block(p, h, heads, root)
    for p, heights, a, unit, c in ((3, (2, 5, 8), 11, 8, 13),
                                    (17, (2, 3, 4), 72, 11, 144)):
        for h in heights:
            B = unit*p**h
            roots = [x for x in range(1, p) if (x*x+a*c) % p == 0]
            assert len(roots) == 2
            for root in roots:
                lift_block(p, h, (a, B, c), root)
            if p == 3:
                lift_block(p, h, (B, c), -c % p)
    for h in (3, 4, 7, 10):
        B = 9*2**h
        lift_block(2, h, (B, 187), None)
        for a, c in ((11, 13), (13, 11)):
            lift_block(2, h, (a, B, c), 1)
    print("Hensel lifts and block bijections: 2, 3, 11, 13, 17")
    T = lcm(60, *(p**3*(p-1) for p in PILOTS))
    for p in (11, 13) + PILOTS:
        mod = p**4 if p in PILOTS else p
        for base in (2, 3, 11, 13, 17):
            if base != p:
                assert pow(base, T, mod) == 1
    for a in O:
        for b in O:
            if a % 2 == 0 and b % 2 == 0:
                assert pow(-a*b, 8, 17) == 1
    print("pilot exponent period:", T)


def mul(left, right, m):
    return [sum(left[j]*right[i-j] for j in range(i+1)) % m for i in range(4)]


def pilot(p, expected):
    assert all(p % i for i in range(2, isqrt(p)+1))
    seen, hits = {}, []
    m = p**4
    B, j = SEED % m, 0
    while (j % 8, B % p) not in seen:
        seen[j % 8, B % p] = j, B
        a, r = row(j)
        assert B % p
        if (2*B+r) % p == 0:
            hits.append(j)
        B = B*(B+r)*pow(a, -1, m) % m
        j += 1
    mu, x = seen[j % 8, B % p]
    period = j-mu
    # Same phase maps as the high word modulo p^4 by exponent design.
    F = [x, 1, 0, 0]
    for j in range(mu, mu+period):
        a, r = row(j)
        G = F[:]
        G[0] += r
        F = [t*pow(a, -1, m) % m for t in mul(F, G, m)]
    F[0] = (F[0]-x) % m
    assert v(F[0], p) == 1
    L = F[1] % p
    d = next(i for i in range(1, p) if pow(L, i, p) == 1)
    assert (hits, mu, period, d) == expected and max(hits) < mu
    h = 0
    for _ in range(d):
        h = (((F[3]*h+F[2])*h+F[1])*h+F[0]) % m
    assert v(h, p) == 2
    return period*d*p


def main():
    charts()
    parabolic()
    scanner_and_transport()
    comparisons()
    high_heads()
    lag = lcm(pilot(197, ([7], 14, 16, 28)),
              pilot(8941, ([0], 17, 256, 8940)),
              pilot(36469, ([0], 257, 624, 9117)))
    assert lag == 121968310254178093655040
    print("least joint cube lag:", lag)
    print("[EXACT COMPUTATION] R12-O PASS (finite checks only)")


if __name__ == "__main__":
    main()
