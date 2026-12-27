# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] R10-A. Finite tests only, not the infinite proof."""
from itertools import product
from collections import Counter
from fractions import Fraction

def window(A, d, past):
    M = 9 ** (d + len(past))
    u = 9 * pow(2*A, -1, M) % M
    def branches(x):
        z = u*x % M
        r = 1
        while (r*r-1-z*z) % M:
            r = (r - (r*r-1-z*z)*pow(2*r, -1, M)) % M
        return ((z-r) % M, (z+r) % M)
    def apply(x):
        for s in reversed(past):
            x = branches(x)[s == '+']
        return x
    xs = [0]
    for _ in range(d):
        xs = [y for x in xs for y in branches(x)]
    base = apply(0)
    guard = 9 ** len(past)
    v = pow(2*A, len(past), 9**d)
    result = []
    for x in xs:
        q, r = divmod((apply(x)-base) % M, guard)
        assert r == 0
        result.append(q*v % (9**d))
    assert len(set(result)) == 2**d
    return result


def collisions(xs, m, lanes=4):
    M = 9**m
    c = Counter({0: 1})
    for _ in range(lanes):
        t = Counter()
        for x in xs:
            for y, n in c.items():
                t[(x+y) % M] += n
        c = t
    assert sum(c.values()) == 2**(lanes*m)
    return sum(a*a for a in c.values())


def signal():
    # Generate every depth independently. No reuse of R9 tables or window code.
    rows = []
    last = Fraction(1)
    for m in range(1, 8):
        xs = window(5, m, '+++++++')
        n = collisions(xs, m)
        e = Fraction(9**m * n, 2**(8*m))
        rows.append((n, e.numerator, e.denominator, (e-last).numerator,
                     (e-last).denominator))
        print('[EXACT COMPUTATION]', m, n, e, e-last)
        assert e > last and e > Fraction(257, 250)**m and e**25 > 2**m
        last = e
    assert rows == [
        (70, 315, 128, 187, 128),
        (4900, 99225, 16384, 58905, 16384),
        (249328, 11360007, 1048576, 5009607, 1048576),
        (10141480, 8317281285, 536870912, 2500957701, 536870912),
        (349724824, 2581362641547, 137438953472, 452138632587, 137438953472),
        (11058087568, 367295069701593, 17592186044416,
         36880651583577, 17592186044416),
        (332353897048, 198704798326221939, 9007199254740992,
         10649722639006323, 9007199254740992)]
    d = 22060664220526986389
    assert d < e*10**18 < d+1
    a = Fraction(257, 250)
    assert a**25 < 2 and a**112 < e < a**113 and 2**111 < e**25 < 2**112
    print('[EXACT COMPUTATION] first depths not excluded: 113, 112')


# [EXACT COMPUTATION] Independent normalized derivatives for the pair test.
# kind 0: rational A=5. kind 1: asymmetric cubic, u=9.
def word(w, x, M, kind):
    u = (9 if kind else 9*pow(10, -1, M)) % M
    deriv = 1
    for sign in reversed(w):
        z = u*x % M
        if kind:
            c = 1 if sign == 1 else 2
            d = 1 + sign*z + 3*c*z*z
            x = (sign+z+sign*z*z*pow(2, -1, M)+c*z**3) % M
        else:
            # Binomial recursion by integer square-root coefficients.
            a = [1]
            r, power = 1, z*z % M
            while power:
                ai = ((int(len(a) == 1) -
                       sum(a[i]*a[-i] for i in range(1, len(a)))) *
                      pow(2, -1, M)) % M
                a.append(ai)
                r = (r+ai*power) % M
                power = power*z*z % M
            assert (r*r-1-z*z) % M == 0
            d = 1+sign*z*pow(r, -1, M)
            x = (z+sign*r) % M
        deriv = deriv*d % M
    return x, deriv  # derivative divided by u^len(w)


def valuation(x):
    assert x
    v = 0
    while x % 3 == 0:
        v += 1
        x //= 3
    return v


def rectangular_test():
    R, L = 2, 5
    alphabet = (-1, 1)
    ext = list(product(alphabet, repeat=R))
    total = 0
    for kind, j in product((0, 1), (0, 1, 3)):
        M = 9**(j+L)
        xs = [word(v, 0, M, kind)[0] for v in ext]
        for tail in product(alphabet, repeat=j):
            table = [[word(a+tail, x, M, kind)[1] for x in xs] for a in ext]
            for i, b, k, t in product(range(4), repeat=4):
                if i == b or k == t:
                    continue
                r = next(d for d in range(R) if ext[i][-1-d] != ext[b][-1-d])
                v = next(d for d in range(R) if ext[k][d] != ext[t][d])
                z = (table[i][k]*table[b][t]-table[i][t]*table[b][k]) % M
                assert valuation(z) == 2*(j+r+1+v)
                assert j+r+1+v < j+L
                total += 1
            for a in ext:
                for x in xs:
                    # Shape through j, older past independent after dilation.
                    d0 = word(a+tail, 0, M, kind)[1]
                    d1 = word(tail, 0, M, kind)[1]
                    assert (d1*word(a+tail, x, M, kind)[1] -
                            d0*word(tail, x, M, kind)[1]) % (9**j) == 0
    assert total == 3168
    print('[EXACT COMPUTATION] rectangular derivative tests:', total)


def finite_entropy_ledger():
    # Entropies in units of 1/N: encode N*H as log2 of an exact fraction.
    # A nonstationary sample tests the telescoping identity including leakage.
    m = 4
    data = []
    for a, c, v in product(range(2**m), range(9**2), range(4)):
        copies = 1 + (a*c+v*a+2*v+c) % 3
        data.extend([(a, 9*c, v)]*copies)
    N = len(data)

    def H(*keys):
        ns = Counter(tuple(k(*row) for k in keys) for row in data)
        z = 1
        for size, n in Counter(ns.values()).items():
            z *= size**(size*n)
        return Fraction(N**N, z)

    def cond(x, *given):
        return H(x, *given)/H(*given)

    def info(x, y, *given):
        val = cond(x, *given)/cond(x, y, *given)
        assert val >= 1
        return val

    P = [lambda a, c, v, j=j: a % 2**j for j in range(m+1)]
    C = [lambda a, c, v, j=j: c % 9**j for j in range(m+1)]
    X = [lambda a, c, v, j=j: (a % 2**j, c % 9**j) for j in range(m+1)]

    def V(a, c, v):
        return v

    def angle(a, c, v):
        return c+v*sum(9**i*((a >> i) & 1) for i in range(m))

    Y = [lambda a, c, v, j=j: angle(a, c, v) % 9**j for j in range(m+1)]
    lhs = Fraction(1)
    gains = Fraction(1)
    leak = Fraction(1)
    for j in range(m):
        lhs *= cond(Y[j+1], X[j], V)
        gains *= info(C[j], P[j+1], P[j])*info(Y[j+1], P[j+1], X[j], V)
        leak *= info(C[j+1], V, X[j], P[j+1])
    assert lhs == cond(C[m], P[m])*gains/leak
    assert lhs <= cond(Y[m], V) and leak <= info(X[m], V)
    print('[EXACT COMPUTATION] finite entropy chain and leakage identity')


def auxiliary():
    assert 9 < 2**4 and 9 > 2**3 and Fraction(9, 8) < 2
    assert Fraction(9, 4)**2 / 9 < 1
    for m in range(1, 5):
        M = 9**m
        for h in (1, 3):
            orbit = {(h*g) % M for g in range(1, M, 9)}
            assert 27*len(orbit) >= M
            assert (M//9) <= 3*len(orbit)
    for w in ('', '+', '-++', '+-+-'):
        for m in (1, 2, 3):
            xs = window(5, m, w)
            ys = window(5, m, ''.join('+' if s == '-' else '-' for s in w))
            assert sorted(ys) == sorted((-x) % (9**m) for x in xs)
            n = collisions(xs, m, 5)
            if w == '+':
                assert n == (252, 63504, 11517408)[m-1]
    for k in (9, 10):
        for j in range(1, 9):
            assert any(1 <= j-t <= 6 for t in range(k-7+1))
    for j in range(9):
        assert any(1 <= (j+r) % 9 <= 6 for r in (0, 4))
        assert (2*j) % 9 in range(9)
    assert len({(2*j) % 9 for j in range(9)}) == 9
    print('[EXACT COMPUTATION] orbits, exponents, reflected counts, controller')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without optimization')
    signal()
    rectangular_test()
    finite_entropy_ledger()
    auxiliary()
    print('[EXACT COMPUTATION] PASS')

