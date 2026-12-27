# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite controls for R11-O. No search over words or growing CRT trees."""
from fractions import Fraction
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled, python3 -B")

O = (8, 11, 16, 13, 16, 11, 8, 13)
START = 24292165005


def lcm(x, y):
    return x // gcd(x, y) * y


def vp(x, p):
    assert x
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def row(j):
    return O[j % 8], O[(j + 1) % 8]


def run(a, b, stop):
    assert b > 3 * a and gcd(a, b) == 1 and b % 2
    rows = []
    for _ in range(stop):
        if a == 1:
            break
        n = (b + a - 1) // a
        n += 1 - n % 2
        r = a * n - b
        assert 0 < r < 2 * a and gcd(a, r) == 1
        g = gcd(r, pow(b, 2, r))
        assert (b * n) % g == 0
        c, y = r // g, b * n // g
        assert gcd(c, y) == 1 and y > c * n and y % 2
        if b.bit_length() < 512:
            assert Fraction(a, b) - Fraction(1, n) == Fraction(c, y)
        rows.append((a, b, n, r, g, 2 * b + r, y))
        a, b = c, y
    return rows


def defects(i, rows, end):
    """Return (destination, two nonzero word defects); end is exclusive."""
    a, _, _, r, g, D, y = rows[i]
    U, V = -r * r, 4 * a * g
    assert V * y - U == D * D
    for j in range(i + 1, end):
        c, b, n, s, f, d, w = rows[j]
        assert (V * b - U) % (D * D) == 0
        assert U and 2 * U + s * V
        assert U % gcd(D * D, b) == 0
        assert (2 * U + s * V) % gcd(D * D, d) == 0
        X, Y = U * (U + s * V), c * f * V * V
        assert X and X % gcd(D * D, w) == 0
        assert (X * f) % gcd(D * D, n) == 0
        assert Y * w - X == (V * b - U) * (V * b + U + s * V)
        yield j, abs(2 * U + s * V), abs(X * f)
        U, V = X, Y


def packing(rows, L):
    # Kill initial layers by lcm, not by deleting every base of a gcd.
    M = 2 * rows[0][1]
    for j, (a, _, _, r, g, _, _) in enumerate(rows):
        M = lcm(M, a * g * r)
        for _, u, v in defects(j, rows, min(len(rows), j + L + 1)):
            M = lcm(M, lcm(u, v))
    survivors = 0
    old = 1
    for i, (_, _, _, _, _, D, _) in enumerate(rows):
        K = lcm(M, old)
        old = lcm(old, D)
        left = D // gcd(D, K)
        if left == 1:
            continue
        survivors += 1
        # gcd(D,X) | K means X contains none of the remaining layers.
        def clear(x):
            return K % gcd(D, x) == 0
        assert all(clear(R[1]) for R in rows[:i + 1])
        assert all(clear(R[2]) for R in rows[:i + 1])
        assert all(clear(R[5]) for R in rows[:i])
        for j in range(i, len(rows)):
            _, _, n, _, _, d, y = rows[j]
            assert clear(gcd(d, n))
            for k in range(j + 1, len(rows)):
                _, b2, n2, _, _, d2, z = rows[k]
                assert clear(gcd(n, n2)) and clear(gcd(n, d2))
                assert clear(gcd(y, d2)) and clear(gcd(y, n2))
                assert lcm(K, gcd(z, D)) % gcd(y, D) == 0
                if k - j <= L:
                    assert clear(gcd(d, n2)) and clear(gcd(d, d2))
            if j > i and not clear(d):
                assert j - i > L
        # Check the sliding-window product with the correct layer truncation.
        for j in range(i, len(rows)):
            z = 1
            for R in rows[j:j + L + 1]:
                for val in (R[2], R[5]):
                    u = gcd(D, val)
                    z *= u // gcd(K, u)
            assert left % z == 0
    return survivors


def finite_rows():
    starts = [(572, 6310610131), (40, 229), (26, 3677), (5, 139)]
    starts += [(a, b) for a in range(2, 24) for b in range(3 * a + 1, 112)
               if b % 2 and gcd(a, b) == 1]
    total = paid = live = 0
    for a, b in starts:
        R = run(a, b, 8)
        total += len(R)
        paid += sum(t[4] > 1 for t in R)
        for i in range(len(R)):
            list(defects(i, R, len(R)))
        live += packing(R, 2)
    assert paid and live
    print("uncapped controls: starts, rows, paid, nonempty packs", len(starts), total, paid, live)


def o_branches():
    for p, cut, expected in [(13, 0, [4, 11]), (13, 4, [6, 9]),
                             (11, 2, [4, 5]), (11, 6, [1, 3, 6, 8])]:
        simple, singular = [], []
        for x in range(1, p):
            y, critical = x, False
            for j in range(cut, cut + 4):
                a, r = row(j)
                if not y:
                    break
                critical |= (2 * y + r) % p == 0
                if j == cut + 3:
                    assert a == p
                    if (y + r) % p == 0:
                        (singular if critical else simple).append(x)
                else:
                    y = y * (y + r) * pow(a, -1, p) % p
        assert simple == expected
        assert singular == ([10] if (p, cut) == (11, 6) else [])
    x = 9
    for j in range(2):
        a, r = row(j)
        assert (2 * x + r) % 11
        if j == 0:
            x = x * (x + r) * pow(a, -1, 11) % 11
        else:
            assert x == 6 and a == 11 and (x + r) % 11 == 0
    for j in (1, 3, 5, 7):
        a, R = row(j)
        _, t = row(j + 1)
        disks = [x for x in range(1, R, 2) if (x * (x + R) - a * (R - t)) % (2 * R) == 0]
        assert disks == ([7, 9] if R == 16 else [1, 7])
    assert (13 + 11) % 16 == 8
    print("O: simple disks and entering charts checked")


def o_seed():
    R = run(8, START, 16)
    assert len(R) == 16
    for j, (a, b, n, r, g, D, y) in enumerate(R):
        assert (a, r) == row(j) and g == 1
        assert gcd(b, 286) == 1 and gcd(D, 572) == (1 if j % 2 == 0 else 2)
        if j < 15:
            assert gcd(n, 286) == 1
        else:
            assert n % 121 == 110 and gcd(n, 26) == 1
            assert a * (n // 11) < b + r and y % 11 == 0
    assert vp(R[15][-1], 11) == 1
    assert (R[15][-1] + 11) % 11 == 0
    assert R[0][5] == 149 * 8941 * 36469
    assert R[7][-1].bit_length() == 7984 and R[15][-1].bit_length() == 2043003
    print("O: common contents through row 14; row 15 label loses exactly 11")
    assert packing(R[:8], 2) > 0
    return R[:8]


def advance(x, j, m):
    a, r = row(j)
    return x * (x + r) * pow(a, -1, m) % m


def trace(p):
    assert p >= 5 and gcd(p, 286) == 1 and all(p % t for t in range(2, isqrt(p) + 1))
    seen, hits = {}, []
    x = START % p
    for j in range(8 * p + 1):
        if not x:
            return hits, j, 0, x
        key = (j % 8, x)
        if key in seen:
            return hits, seen[key], j - seen[key], x
        seen[key] = j
        if (2 * x + row(j)[1]) % p == 0:
            hits.append(j)
        x = advance(x, j, p)
    raise AssertionError("finite functional graph overflow")


def jet_return(p, mu, L, base, order):
    # On base+pZ_p, use the return polynomial modulo p^4, in powers of x-base.
    m = p ** 4
    jet = [base, 1, 0, 0]
    for j in range(mu, mu + L):
        a, r = row(j)
        jet = [(r * jet[k] + sum(jet[h] * jet[k-h] for h in range(k+1)))
               * pow(a, -1, m) % m for k in range(4)]
    mult = jet[1] % p
    assert (jet[0] - base) % p == 0 and mult
    assert pow(mult, order, p) == 1 and all(pow(mult, i, p) > 1 for i in range(1, order))
    x = START % m
    for j in range(mu):
        x = advance(x, j, m)
    assert x % p == base
    def jump(v):
        z = v - base
        assert z % p == 0
        return (jet[0] + z * (jet[1] + z * (jet[2] + z * jet[3]))) % m
    for arg in (x, base, base + p, base - p):
        v = arg
        for j in range(mu, mu + L):
            v = advance(v, j, m)
        assert jump(arg) == v
    assert vp(jump(x) - x, p) == 1
    v = x
    for _ in range(order):
        v = jump(v)
    assert vp(v - x, p) == 2
    if p == 197:
        for _ in range((p - 1) * order):
            v = jump(v)
        assert vp(v - x, p) == 3
    return mult


def fates(R):
    tests = [(8941, [0], 17, 256, 3367, 8940), (36469, [0], 257, 624, 16291, 9117),
             (197, [7], 14, 16, 84, 28), (149, [0, 30], 33, 16, 138, 148),
             (13921, [2], 122, 0, None, None), (19, [5], 2, 8, None, None),
             (5851, [6], 5, 280, None, None)]
    lag = 1
    for p, hits, mu, L, mult, order in tests:
        h, t, ell, base = trace(p)
        assert (h, t, ell) == (hits, mu, L)
        i = h[0]
        assert vp(R[i][5], p) == 1 and R[i][1] % p and R[i][4] == 1
        if mult:
            assert all(j < mu for j in h)
            assert jet_return(p, mu, L, base, order) == mult
            assert 2 * (mu + L) - len(h) - 2 <= 8 * (p - 1)
            if len(h) == 1:
                lag = lcm(lag, L * order * p)
        elif L:
            assert i >= mu
        print("O exterior:", p, h, mu, L, mult, order)
    assert lag == 121968310254178093655040
    print("common third-digit lag", lag)


def anchors():
    # Exact examples of the one-sided near-rational step.
    tests = good = spikes = 0
    for n in (8, 12, 16):
        F = 1
        for i in range(1, n + 1):
            F = lcm(F, i)
        M = (2 ** (3 * n)) * F * F
        assert 2 ** n <= M // (n * n * 2 ** n) and M <= 2 ** (7 * n)
        J = {a * b * 2 ** h for a in range(1, n+1) for b in range(1, n+1)
             for h in range(n+1)}
        assert all(M % j == 0 for j in J)
        for x in [0, 1, M-1, M//2, M//2 + 1, M//2 - 1, START] + [M*i//173 for i in range(173)]:
            tests += 1
            x %= M
            if any(5*(M//j) >= 2*n*((M//j) - x % (M//j)) for j in J):
                spikes += 1
                continue
            good += 1
            assert any((q*x % M)*n*(2**n) < M for q in range(1, n+1))
    assert good and spikes
    print("one-sided controls: total, close, spike", tests, good, spikes)


def rational_spectrum():
    # No tree lifting: the rational orbit modulo the ordinary *denominator*.
    calls = 0
    for p, q in ((2, 11), (2, 13), (11, 13)):
        for d in range(2, 44):
            if gcd(d, p*q) > 1:
                continue
            group = {1}
            while True:
                z = group | {a * b % d for a in group for b in (p, q)}
                if z == group:
                    break
                group = z
            for A in (-1, 1, 5, 17):
                if gcd(abs(A), d) > 1:
                    continue
                c = min((A*u) % d for u in group)
                assert min((u*A*pow(A, -1, d)) % d for u in group) == 1
                assert Fraction(d, c) > 1
                for u in group:
                    s = (A * pow(u, -1, d)) % d
                    assert (s*u-A) % d == 0 and d - s in {(-A*v) % d for v in group}
                    calls += 1
    assert calls
    z = Fraction(1, 3)
    for j in range(8):
        a, r = row(j)
        z = z * (z + r) / a
        assert vp(z.denominator, 3) == 2**(j+1)
    print("rational group checks and escaping denominator", calls, vp(z.denominator, 3))


def exterior_ratios():
    # Formal rational comparison, not greedy reselection. Active units at 2,11,13.
    S = (2, 11, 13)
    def order(x, p):
        return vp(x.numerator, p) - vp(x.denominator, p)
    def exterior(x):
        z = x
        for p in S:
            z /= Fraction(p)**order(x, p)
        assert z.denominator == 1 and gcd(z.numerator, 286) == 1
        return z.numerator
    count = even_events = odd_events = 0
    for start in (Fraction(33), Fraction(121), Fraction(13*11, 2), Fraction(401, 11)):
        z = start
        for j in range(10):
            a, r = row(j)
            n = (z + r) / a
            y = z * n
            B, N = exterior(z), exterior(n)
            assert B * N == exterior(y)
            correction = Fraction(1)
            exponents = {}
            for p in S:
                h, k = order(z, p), order(y, p)
                exponents[p] = 2*h-k
                correction *= Fraction(p)**exponents[p]
                if a % p == 0:
                    assert (2*h == k) == (h == k == 0)
                if p > 2 and j > 0 and h > 0:
                    # An isolated positive order at a head itself needs its entering row.
                    if a % p or h >= 2:
                        assert k > 0
            assert Fraction(a*N, B) == (1 + r/z)*correction
            if min(exponents[11], exponents[13]) >= 0:
                two = order(z, 2)
                if (j % 2 == 0 and two > 0) or (two < 0 and a == 16):
                    assert exponents[2] >= 4 and a * N > 11 * B
                    even_events += 1
                if j % 8 in (1, 3) and exponents[2] == 0 and exponents[a] >= 1:
                    assert a * N > 11 * B
                    odd_events += 1
            count += 1
            z = y
    assert even_events and odd_events
    print("rational exterior ratio rows, even and odd events", count, even_events, odd_events)


def coding():
    tm = [bin(i).count("1") % 2 for i in range(256)]
    v = [(i * i // 7) % 2 for i in range(len(tm))]
    seq = [y for j, x in enumerate(tm) for y in (0, 0, 0, 1, x, 1, v[j], 1)]
    assert [j for j in range(len(seq)-2) if seq[j:j+3] == [0, 0, 0]] == list(range(0, len(seq), 8))
    for word, extra in [(tm, 0), (seq, 16)]:
        for d in range(1, len(word)):
            length = 0
            for j in range(len(word)-d):
                length = length + 1 if word[j] == word[j+d] else 0
                assert length < 5*d + extra
    print("marker controls: symbols", len(seq))


if __name__ == "__main__":
    finite_rows()
    o_branches()
    fates(o_seed())
    anchors()
    rational_spectrum()
    exterior_ratios()
    coding()
    print("[EXACT COMPUTATION] PASS (finite controls only)")
