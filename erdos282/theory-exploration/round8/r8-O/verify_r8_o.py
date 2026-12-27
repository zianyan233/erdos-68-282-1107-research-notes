# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R8-O: exact local controls. No periodic-word or CRT search."""
from fractions import Fraction as Q
from math import gcd

if not __debug__:
    raise RuntimeError("assertions required")


def v(p, z):
    assert z
    e = 0
    while z % p == 0:
        e += 1
        z //= p
    return e


def replay(a, b, expected):
    original = Q(a, b)
    first = None
    total = squares = correction = weighted = Q(0)
    weight = Q(0)
    for i, (head, raw, fee) in enumerate(expected):
        assert a == head and b > 3*a and b % 2 and gcd(a, b) == 1
        n = (b+a-1)//a
        n += 1-n % 2
        if first is None:
            first = n
        d = a*n-b
        assert n % 2 and (n-2)*a < b <= n*a and d == raw
        total += Q(1, n)
        if not d:
            assert fee is None and a == 1 and n == b
            assert i == len(expected)-1 and total == original
            break
        g = gcd(d, b*n)
        assert g == fee == gcd(d, b*b)
        if g in (9, 49):
            p = 3 if g == 9 else 7
            assert v(p, b) == v(p, n) == 1 and (b*n//g) % p
        z, s, q = Q(a, b), Q(d, a), Q(1, n)
        a, b = d//g, b*n//g
        Z = Q(a, b)
        assert z-q == Z == s*z*z/(1+s*z)
        assert z*z+q*q == Z*Z+2*Z/s
        squares += q*q
        correction += 2*Z/s
        assert squares-correction == Z*Z-original**2
        weighted += q*q+weight*q
        weight -= 2/s
        assert weighted == -original**2+Z*Z-weight*Z
        assert total+Z == original
    else:
        raise AssertionError("missing terminal row")
    print("first", first, "heads", [r[0] for r in expected], "terminal equality")


def shear():
    # H_l = (-z)^l + q^l, as a polynomial in Z=z-q, low degree first.
    for s in (Q(1, 7), Q(3, 2), Q(18, 17), Q(98, 97), Q(199, 100)):
        older, old = [2], [0, -1]
        for l in range(2, 10):
            coeff = [Q(0)]*(l+1)
            for i, c in enumerate(old):
                coeff[i+1] -= c
            for i, c in enumerate(older):
                coeff[i+1] += c/s
            assert coeff[l] == (-1)**l and coeff[l-1] == (-1)**l*l/s
            for x in range(4, 4+2*l+1):
                z, q = Q(1, x), 1/(x+s)
                Z = z-q
                assert sum(c*Z**i for i, c in enumerate(coeff)) == (-z)**l+q**l
            old, older = coeff, old
    print("power shear: degrees 2..9, five gaps")


def block(p, t):
    # A=1,...,p-1. Do not count the derivative at a possible terminal fee.
    hits = []
    for A in range(1, p):
        if A < p-1 and (2*t+A+1) % p == 0:
            hits.append(A)
        t = t*(t+A+1)*pow(A, -1, p) % p
    return t, hits


def gates():
    for p in (3, 5, 7, 19):
        B = [x for x in range(p) if block(p, x)[0] == p-1]
        D = [x for x in range(p) if block(p, x)[0] == 0]
        if p in (3, 19):
            assert B == [p-1]
        else:
            assert B == [*range(1, p-2), p-1] and D == [0, p-2]
            assert all(not block(p, x)[1] for x in B[:-1]+D)
            assert all((2*x) % p for x in (1, p-1))
        assert block(p, p-1)[1] == [1]
        # Affine forcing at the locked branch for arbitrary first-order
        # increment offsets. The coefficients telescope to -1.
        mult = 1
        for A in range(1, p):
            m = (A-1)*pow(A, -1, p) % p
            for y in range(p):
                for offset in range(p):
                    b, a, k = -1+p*y, A+p, 1+p*offset
                    y1 = (m*y-offset*pow(A, -1, p)) % p
                    assert (b*(b+a+k)-a*(-1+p*y1)) % (p*p) == 0
            if A > 1:
                mult = mult*m % p
        assert mult == p-1
        print("p", p, "B", B, "D", D)


def small_edges():
    edges = []
    for A in (2, 4, 8):
        for M in range(3, min(2*A, 8), 2):
            for C in (2, 4, 8):
                for fee in range(1, 2*M, 2):
                    if fee*C >= 2*M or gcd(M, fee*C) > 1:
                        continue
                    if not any((A*n*n+fee*C) % M == 0 for n in range(M)):
                        continue
                    ds = {(C-y*(y+fee*C)*pow(M*fee, -1, 8)) % min(2*C, 8)
                          for y in (1, 3, 5, 7)}
                    assert len(ds) == 1
                    edges.append((A, M, C, fee, ds.pop()))
    assert len(edges) == 13
    # Every edge not immediately dead leads to a strictly lower rank.
    rank = {(2, 3): 4, (4, 3): 1, (4, 5): 2, (4, 7): 5,
            (8, 3): 3, (8, 5): 5, (8, 7): 5}
    for A, M, C, fee, d in edges:
        assert rank.get((C, d), 0) < rank[A, M]
    print("dyadic edges (A,M,C,fee,d*)", edges)
    # At depth 1 or 2 the odd square map with C divisible by 4
    # covers one class mod 8. Test its first two free output digits.
    for C in (4, 8, 16):
        for fee in (1, 3, 5):
            for h in (1, 2, 3, 4):
                for z in range(1, 2**h, 2):
                    k = max(3, h+1)
                    mod = 2**(k+2)
                    out = {y*(y+fee*C) % mod for y in range(z, mod, 2**h)}
                    assert out == set(range(z*(z+fee*C) % 2**k, mod, 2**k))
    print("dyadic full images: representative depths 1..4")


def odd_losses():
    # Incoming p-head after complete erasure: remove p^(2E) from
    # b(b+d), d=p^(2E+q)D, b=p^E u. The normalized derivative is a unit.
    for p in (3, 5, 7, 19):
        for E in (0, 1, 2):
            for q in (1, 2):
                for unit in range(1, p):
                    D = p**(E+q)
                    assert (2*unit+D) % p
                    outs = {((u*(u+D)-unit*(unit+D))//p) % p
                            for u in (unit+p*j for j in range(p))}
                    assert len(outs) == p
    print("odd normalized incoming images: all first free digits")


if __name__ == "__main__":
    shear()
    suffix = [(2, 3, 1), (3, 4, 1), (4, 5, 1), (5, 6, 3),
              (2, 1, 1), (1, 0, None)]
    replay(14, 5851, [(14, 15, 1), (15, 16, 1), (16, 17, 1), (17, 18, 9)] + suffix)
    replay(97, 581, [(97, 98, 49)] + suffix)
    gates()
    small_edges()
    odd_losses()
    print("[EXACT COMPUTATION] PASS")
