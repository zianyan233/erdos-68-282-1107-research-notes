# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact finite controls for R14-X. Run with python3 -B, assertions enabled."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from typing import NamedTuple


class Row(NamedTuple):
    M: int
    V: int
    n: int
    g: int
    s: int
    t: int
    U: int

    def gap2(self):
        return F(self.g**2 * self.U, self.V)

    def trace(self):
        return 2 + F(4*self.s**2, self.U)


def step(M, V):
    assert V > 0
    n = 1 + isqrt((M*M-1)//V)
    assert (n-1)**2*V < M*M <= n*n*V
    g = gcd(n, M)
    s, t = M//g, n//g
    U = t*t*V-s*s
    assert U >= 0 and gcd(s, t) == gcd(t, U) == 1
    assert n*s == lcm(M, n) == M*t and U*g*g == n*n*V-M*M
    return Row(M, V, n, g, s, t, U)


def path(D, V, count):
    M = D
    out = []
    for _ in range(count):
        r = step(M, V)
        out.append(r)
        if not r.U:
            break
        M, V = M*r.t, r.U
    return out


def sq(v):
    return isqrt(v)**2 == v


def square_check(r):
    assert r.U and sq(r.V)
    m = step(r.n*r.s, r.U).n
    k = isqrt(r.V)*r.t-r.s
    assert r.s >= r.n and k >= 1 and r.U == k*(2*r.s+k)
    assert (r.U == 2*r.n+1) == (r.M == r.n**2 and r.V == (r.n+1)**2)
    assert 2*(m-1)**2 < r.n**2*r.s
    assert (r.n*r.s)**3 > 4*(m-1)**4
    return m


def x4():
    cells = endpoints = 0
    for b in range(1, 70):
        for M in range(b+1, 760):
            r = step(M, b*b)
            if not r.U:
                assert M % b == 0
                endpoints += 1
            else:
                square_check(r)
                cells += 1
    for n in range(2, 501):
        r = step(n*n, (n+1)**2)
        assert r.n == n and r.g == n and r.t == 1 and r.U == 2*n+1
        square_check(r)
    assert square_check(step(4, 9)) == 2  # next ordinary ceiling, not unused rule
    # R=9/625 at M=1 versus the cleared scale M=25.
    assert step(25, 9).n == 9 and 9**3 < 4*(step(225, 104).n-1)**4
    print("X4 square strict/end/sharp-grid", cells, endpoints, 499)
    for b in range(3, 51):
        r = step(b**3, b*b+1)
        assert (r.n, r.t, r.U) == (b*b, 1, 1)
        assert not step(r.M, r.U).U
        # r^2 - (b^2-1)y^2 = 1; arbitrarily large roots at fixed b.
        A, T, y = b*b-1, b, 1
        for _ in range(7):
            T, y = 2*T*T-1, 2*T*y
            assert T*T-A*y*y == 1
            a = step(A*y, A)
            assert a.n == T and a.U == A and a.g == 1
    print("X4 near +1 / -1 Pell", 48, 48*7)
    exits = repeats = doubles = 0
    for T0 in range(3, 56):
        for h0 in range(1, 2*T0):
            if T0*h0 < 8:
                continue
            T, H = T0, h0
            V = T*T-1
            M = H*V
            while True:
                r = step(M, V)
                assert r.n == H*T and r.gap2() == H*H
                M, V = M*r.t, r.U
                b = step(M, V)
                assert b.n == H*T*T-H//2 and b.U > 0
                if H % 2 == 0:
                    doubles += 1
                    T, H = 2*T*T-1, H//2
                elif H == 1:
                    repeats += 1
                    H = T
                else:
                    a = (H-1)//2
                    J = gcd(a, T)**2*gcd((a+1)**2, T*T-1)
                    assert J == gcd(b.n**2, r.n**2*(T*T-1))
                    assert b.U*J >= H*T*T+a*a and b.U*H**3 >= 16*T*T
                    exits += 1
                    break
    print("X4 aligned D/R/exits", doubles, repeats, exits)


def order(a, p):
    assert a > 0
    k = 0
    while a % p == 0:
        a //= p
        k += 1
    return k


def primes(n):
    return [p for p in range(2, n+1) if all(p % k for k in range(2, isqrt(p)+1))]


def factors(n):
    f = []
    p = 2
    while p*p <= n:
        while n % p == 0:
            f.append(p)
            n //= p
        p += 1
    if n > 1:
        f.append(n)
    return f


def ord_rat(z, p):
    return order(z.numerator, p)-order(z.denominator, p)


def common(a, b):
    S = a.s*a.t
    J = gcd(S, b.s)
    assert b.M % S == 0 and b.g % (S//J) == 0
    X, Y = a.trace()**2-2, b.trace()
    assert X-2 == F(16*a.V*S*S, a.U*a.U)
    assert Y-2 == F(4*b.s*b.s, b.U)
    # Twice the common order, computed directly from both reduced traces.
    for p in {2, *factors(J), *factors(a.V), *factors(b.V)}:
        twice = max(0, min(ord_rat(X-2, p), ord_rat(Y-2, p)))
        assert twice >= 2*order(J, p)-2*order(a.U, p)-order(b.U, p)
    return J


def cheb(z, k):
    a, b = 2, z
    for _ in range(k):
        a, b = b, z*b-a
    return a


def x2():
    counts = [0]*3
    matches = [0]*3
    for M in range(12, 226):
        for V in range(2, min(51, (M*M-1)//49+1)):
            rows = path(M, V, 4)
            for j, b in enumerate(rows[1:], 1):
                if not b.U:
                    continue
                a = rows[0]
                common(a, b)
                counts[j-1] += 1
                matches[j-1] += sq(a.V*b.V)
                x2 = F(a.M*a.M, a.V)
                for r in rows[:j]:
                    x2 *= 1 + x2/r.gap2()
                assert x2 == F(b.M*b.M, b.V)
    print("X2 distances 1/2/3 tested", counts, "matches", matches)
    for M, V, d, J in [(182, 203, 2, 1), (17, 3, 3, 85)]:
        rows = path(M, V, d+1)
        assert common(rows[0], rows[d]) == J
        assert sq(rows[0].V*rows[d].V)
        assert all(not sq(a.V*b.V) for a, b in combinations(rows[:d], 2))
        print("X2 return", [r.V for r in rows], "J", J)
    ratios = [(l, k) for k in range(1, 129) for l in range(1, 257)
              if gcd(l, k) == 1 and l-gcd(2*k, l) <= min(k, 2*l-2*k)]
    assert ratios == [(1, 1), (2, 1), (3, 2), (4, 3)]
    for (l, k), (M, V) in zip(ratios, [(24, 2), (16, 2), (2385, 12), (140, 5)]):
        a, b = path(M, V, 2)
        assert cheb(a.trace(), l) == cheb(b.trace(), k)
    for z in (3, 4, 7, F(13, 4)):
        for k in range(1, 15):
            assert cheb(z, 2*k) == cheb(z, k)**2-2
            assert (z+1)**2*(z*z-4) == (z*z+z-2)**2-4*z-8
    print("X2 adjacent ratios", ratios)


def row_s(M, V, length):
    rs = path(M, V, length)
    a, b, c = rs[:3]
    H2 = a.gap2()
    H = F(isqrt(H2.numerator), isqrt(H2.denominator))
    assert H*H == H2
    z = 2*a.n/H
    C = H/(z+1)
    assert 0 < C < 1 and not sq((z+2).numerator*(z+2).denominator)
    assert b.n == C*z*(z-1)*(z+2)/4
    assert b.gap2() == C*C*(z+2)*z*z/4
    assert b.trace() == z**3-3*z
    x2 = (C*z*(z*z-1)*(z+2)/8)**2*(z-2)
    assert x2 == F(c.M**2, c.V)
    assert (c.n-1)**2 < x2 <= c.n**2
    assert c.U*c.g**2 == c.V*(c.n**2-x2)
    return z, C, rs


def cert_data(d):
    # Low to high: f(Y+d) with f(z)=z(z^2-1)(z+2).
    f = [1]
    for k in (0, -1, 1, -2):
        f = [x+(d-k)*y for x, y in zip([0]+f, f+[0])]
    h = [1]
    for j in range(1, 6):
        h.append(h[-1]*F(3-2*j, 2*j)*(d-2))
    r = [sum(f[i]*h[i-j] for i in range(max(j, 0), 5)) for j in range(-1, 5)]
    return r[0], [sum(r[i+1]*(k-d)**i for i in range(5)) for k in KS]


KS = (0, 1, -1, 2, -2)


def certificates(d):
    L, vals = cert_data(d)
    roots = [(k-d)*v*v for k, v in zip(KS, vals)]
    return [L]+vals+[a-b for a, b in combinations(roots, 2)]


def interpolate(values):
    # Lagrange at 0,...,9 (degree at most 9).
    out = [F(0)]*len(values)
    for i, value in enumerate(values):
        f = [value]
        for j in range(len(values)):
            if i != j:
                f = [(x-j*y)/F(i-j) for x, y in zip([0]+f, f+[0])]
        out = [x+y for x, y in zip(out, f)]
    while out[-1] == 0:
        out.pop()
    return out


def cert_check():
    witnesses = [11,13,19,3,13,11,19,13,29,19,11,11,17,31,11,19]
    rows = [certificates(d) for d in range(10)]
    for values, p in zip(zip(*rows), witnesses, strict=True):
        co = interpolate(values)
        for a in (2, -2):
            while sum(c*a**i for i, c in enumerate(co)) == 0:
                co.reverse()
                for j in range(1, len(co)):
                    co[j] += a*co[j-1]
                assert co.pop() == 0
                co.reverse()
        den = lcm(*(c.denominator for c in co))
        vals = [int(v*den) for v in co]
        g = gcd(*vals)
        vals = [v//g for v in vals]
        assert vals[-1] % p and p in primes(p)
        assert all(sum(v*x**i for i, v in enumerate(vals)) % p for x in range(p))
    print("X3 shifted-square certificates", len(witnesses), "primes", witnesses)


def x3():
    samples = 0
    for a in (2, 6, 10, 14, 22, 74, 102):
        A = a*a-1
        T, y = 1, 0
        for k in range(1, 32):
            T, y = a*T+A*y, T+a*y
            if k < 3 or not k % 2:
                continue
            q, r = isqrt((T-1)//(a-1)), isqrt((T+1)//(a+1))
            assert (a-1)*q*q == T-1 and (a+1)*r*r == T+1 and q*r == y
            z, C, rows = row_s((2*T+1)*A*y, 4*A, 3)
            assert (z, C) == (2*T, F(1, 2))
            assert [b.V for b in rows] == [4*A, A, 2*(a-1)]
            assert rows[1].g == T//2*(a+1)*r
            samples += 1
    print("X3 Pell S samples", samples)
    for M, V in [(2385, 12), (5630366, 2583), (15912, 975)]:
        z, C, rows = row_s(M, V, 5)
        print("X3 S", M, str(z), str(C), [r.V for r in rows])
    cert_check()

def ledger(D, V, length, detail=False):
    rs = path(D, V, length)
    M = Q = D
    B = K = 1
    total = F(V, D*D)
    hist = [D, D]
    out = []
    for r in rs:
        assert M == r.M and r.V == M*M*total
        total -= F(1, r.n*r.n)
        B *= r.n
        K *= gcd(Q, r.n)
        Q = lcm(Q, r.g)
        M *= r.t
        hist.append(r.n)
        assert M*M*total == r.U and K*Q*M == D*D*B and M == lcm(*hist)
        assert Q == lcm(*(gcd(a,b) for a,b in combinations(hist, 2)))
        if detail:
            assert prod(factors(M)) == M
            print(" ", r.n, r.g, r.t, r.U, M, order(M, 2), Q, K, factors(r.t))
        out.append((r, M, Q, K))
    return out


def scan():
    # Exhaust the stated rectangle; do not count a stop as a return.
    hits = []
    for V in range(2, 31):
        for D in range(7*isqrt(V), 121):
            if D*D <= 49*V:
                continue
            large = False
            returns = []
            for i, r in enumerate(path(D, V, 5), 1):
                if r.U > 300:
                    large = True
                elif r.U <= 30:
                    if large and r.U:
                        returns.append(i)
                    large = False
            if len(returns) >= 2:
                hits.append((D, V, returns))
    assert (56, 30, [2, 5]) in hits
    print("X5 scan B=30 peak>300", hits)


def guard(E, limit, pl):
    ps = [p for p in pl if E % p == 0]
    assert not E % 2 or any(p % 4 == 3 for p in ps)
    for b in range(1, limit+1):
        if E % 2 == 0 and b % 4 != 3:
            continue
        if all(pow(-b, (p-1)//2, p) == 1 for p in ps):
            return b
    return limit+1


def x5():
    scan()
    for D, V, lifts in [(56, 30, [494,10,794,1546,10]),
                        (95, 81, [776,79,7971,30536699,23]),
                        (5355,43,[26002,7]), (472,38,[2518,2637414,38])]:
        print("X5 seed", D, V, "n g t U M+ v2 Q+ K+ factors(t)")
        entries = ledger(D, V, len(lifts), True)
        assert [r.U for r, *_ in entries] == lifts
        assert step(entries[-1][1], lifts[-1]).U > 0
    hist = ledger(5355,43,6)
    assert [r.V for r,*_ in hist] == [43,26002,7,7,7,7]
    assert [order(hist[-1][-1], p) for p in (2,19,43)] == [1,3,2]
    print("X5 5355 exit", hist[-1][0].U, "K6 orders 2,19,43", [1,3,2])
    print("X5 reset next lifts", [path(D,V,k)[-1].U for D,V,k in
                                   [(56,30,6), (95,81,6), (472,38,4)]])
    pl = primes(1499)[1:]
    minima = []
    for j, (r, M, Q, _) in enumerate(ledger(31, 11, 20), 1):
        E = M//Q
        bound = guard(E, 10000, pl)
        assert not sq(r.U) and r.U >= bound > max(j,10)
        assert E % 2 or r.U % 4 == 3
        for p in pl:
            if E % p == 0:
                assert pow(-r.U, (p-1)//2, p) == 1
        minima.append(bound)
    print("X5 D=31 first unblocked (10001=censored)", minima)
    a = ledger(51,28,3)
    b = ledger(117,77,5)
    assert all(guard(M//Q, 10, pl) > 10 for _,M,Q,_ in a[:2])
    assert a[-1][0].U == 10 and b[-1][0].U == 0
    print("X5 guard failures", [(r.n,r.U,M//Q) for r,M,Q,_ in a],
          [r.U for r,*_ in b])
    # Record-refill congruence, independently of the dynamics.
    triples = [(a,b,3-a-b) for a in range(1,4) for b in range(4-a)
               if (a+4*b) % 8 == 6]
    assert triples == [(2,1,0)]
    print("X5 three-row record counts", triples)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    x4()
    x3()
    x2()
    x5()
    print("[EXACT COMPUTATION] R14-X PASS (finite controls only)")
