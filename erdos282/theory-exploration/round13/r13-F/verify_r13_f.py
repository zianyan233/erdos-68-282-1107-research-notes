# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Standalone exact finite checks. No asymptotic or infinite-orbit certification."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, lcm

if not __debug__:
    raise RuntimeError("assertions required")


def ceilroot(z):
    return isqrt((z.numerator-1)//z.denominator)+1


def val2(z):
    assert z > 0
    return (z & -z).bit_length()-1


def row(M, V):
    x2 = F(M*M, V)
    n = ceilroot(x2)
    assert (n-1)**2 < x2 < n*n
    d = gcd(n, M)
    W = lcm(n, M)
    U = (n//d)**2*V-(M//d)**2
    assert U > 0 and F(U, W*W) == 1/x2-F(1, n*n)
    return n, W, U


alignment_hits = 0


def edge(n, Q, M, V):
    global alignment_hits
    # R = 1/x^2; check a genuine subtraction before testing the exit.
    assert F(M*M, V) == n*n*(1-1/Q**2)
    m, B, W = row(M, V)
    assert n == m and F(B*B, W) == n*n*(Q*Q-1)
    N, C, Z = row(B, W)
    u, v = Q.numerator, Q.denominator
    lam = n/Q
    r, s = lam.numerator, lam.denominator
    h = 2*s*v*v*N-r*(2*u*u-v*v)
    J = gcd(N*N, n*n*(u*u-v*v))
    gap = N*N-F(B*B, W)
    assert Z*J >= gap and F(Z) == gap*W/gcd(B, N)**2
    assert h < 2*s*v*v
    if h == 0:
        assert F(N*N, 1)/gap == (2*Q*Q-1)**2
        assert F(N)/(2*Q*Q-1) == lam/2
        return "D"
    if h == r*v*v:
        assert F(N*N, 1)/gap == Q*Q and N/Q == n and lam < 2
        L, _, Y = row(C, Z)
        k = 2*s*v**3*L-r*u*(2*u*u-v*v)
        if k > 0:
            A = gcd(L*L, N*N*(u*u-v*v))
            assert gcd(L, N) <= r*k*k
            if k == r*v**3:
                alignment_hits += 1
                assert gcd(L*L, u*u-v*v) <= (r*v*v)**2*2*v*(u+v)
            else:
                assert (k*k-r*r*v**6)**2 % gcd(L*L, u*u-v*v) == 0
            assert Y*A*2*s*v**3 >= L
        assert k >= 0
        return "RD" if not k else "R+"
    if h > 0:
        assert gcd(N, n) <= h*abs(h-r*v*v)
        assert (h+r*v*v)**2 % gcd(N*N, u*u-v*v) == 0
        assert 2*s*v*v*Z*J >= N
    return "+" if h > 0 else "-"


def rational_tests():
    # Integral alignment: v = r = s = 1, N = 49 and L = 340 give k = 1.
    Q, n = F(7, 1), 7
    x2 = n*n*(1-1/Q**2)
    assert x2 == 48 > (n-1)**2
    M, V = x2.numerator, x2.numerator*x2.denominator
    before = alignment_hits
    assert edge(n, Q, M, V) == "R+"
    assert alignment_hits == before+1

    counts = {}
    for u in range(3, 56):
        for v in range(2, u):
            if gcd(u, v) != 1:
                continue
            Q = F(u, v)
            for n in range(8, min(36, 2*u*u//(v*v)+1)):
                x = n*n*(1-1/Q**2)
                if x <= (n-1)**2:
                    continue
                y = n*n*(Q*Q-1)
                if y == ceilroot(y)**2:  # next subtraction terminates
                    continue
                M = x.numerator
                mode = edge(n, Q, M, M*x.denominator)
                counts[mode] = counts.get(mode, 0)+1
    assert {'D', 'RD', 'R+', '+', '-'} <= counts.keys()
    print('nonintegral Q:', counts)


def integral_tests():
    starts = exits = repeats = 0
    for t0 in range(3, 81):
        for g0 in range(1, 2*t0):
            if t0*g0 < 8:
                continue
            starts += 1
            t, g = t0, g0
            M, V = g*(t*t-1), t*t-1
            paid = False
            for _ in range(16):
                n, B, W = row(M, V)
                assert n == g*t and W <= V and V % W == 0
                N, C, Z = row(B, W)
                assert N == (g*(2*t*t-1)+1)//2
                if g % 2 == 0:
                    t, g = 2*t*t-1, g//2
                    paid = True
                elif g == 1:
                    repeats += 1
                    g = t
                else:
                    a = (g-1)//2
                    E = g*t*t+a*a
                    assert C*C*E*W == Z*B*B*N*N
                    J = gcd(N*N, n*n*(t*t-1))
                    assert J == gcd(a, t)**2*gcd((a+1)**2, t*t-1)
                    assert Z*J >= E and Z*g**3 >= 16*t*t
                    assert isqrt(E)**2 != E or N % isqrt(E)
                    if g == t:
                        assert J <= 2*(t+1) and 3*Z >= t*t
                    elif paid:
                        assert g*g <= t and Z**5 >= N
                    if paid or g0 == 1:
                        assert 3**5*Z**5 >= N
                    exits += 1
                    break
                M, V = B, W
            else:
                raise AssertionError('no exit')
    assert starts == exits
    print('integral starts/exits, repeats:', exits, repeats)


def pell():
    cnt = 0
    for s, b in [(3, 2), (17, 12), (99, 70), (577, 408)]:
        for r in range(1, 10):
            if 2**r >= 2*s or 2**r*s < 8:
                continue
            M, V, T = 2*b*2**r, 2, s
            w = val2(M)
            for j in range(r):
                n, M, V = row(M, V)
                assert n == 2**(r-j)*T and V == 2 and val2(M) == w
                T = 2*T*T-1
            for n0 in [T, T*T]:
                n, M, V = row(M, V)
                assert n == n0 and V == 2 and val2(M) == w
            N, M, V = row(M, V)
            assert N == T**3-(T-1)//2 and N % 2
            assert V == 4*T*T-3*T+1 and val2(M) == w
            assert row(M, V)[0] == ceilroot(F(M*M, V))
            cnt += 1
    M, V = 192, 2
    lifts = [V]
    for _ in range(6):
        _, M, V = row(M, V)
        lifts.append(V)
    assert lifts == [2]*6+[3145168096063177073439746]
    print('Pell exits:', cnt, 'D=192:', lifts)
    # New dyadic record, starting and ending at a lift 2 mod 8.
    for size in range(1, 7):
        for a in product((0, 1, 4), repeat=size):
            if 1 in a and sum(a) % 8 == 6:
                assert size >= 3 and (size > 3 or sorted(a) == [1, 1, 4])


def separators():
    s, b, e, M = 17, 12, 3, 192
    sep = []
    for i in range(13):
        assert M == 2*b*2**e
        n, B, Z = row(M, 2)
        if e:
            chosen = 2**e*s
            assert n == chosen and Z == 2
            e -= 1
        else:
            chosen = 2**(2*i+5)*s
            assert n == s < chosen and F(1, (chosen-1)**2) < F(2, M*M)
            assert Z == 2 and B != lcm(M, chosen)
            e = i+1
            sep.append(i)
        M = lcm(M, chosen)
        s, b = 2*s*s-1, 2*s*b
    assert sep == [3, 8]
    print('real word: old lift misses separators', sep)


def x12():
    for sign in [1, -1]:
        states = set(range(5))
        for j in range(3):
            states = {t*x % 5 for x in states for t in (2, 3)
                      if (1-t)*x % 5 in (3*sign % 5, -sign % 5)}
            assert bool(states) == (j < 2)
    # Finite X12 price window (R12-F design); take one rational in all ten cells.
    D = 2**160
    A, avoid, roots, prices, W = D, 5*D, [], [], D*D
    for m in (3, 7, 3):
        l, j = (F(3, 2), F(7, 5)) if m == 3 else (F(19, 10), F(19, 10))
        B = isqrt(int(A**3/l))
        C = isqrt(int(B**3/j))
        abc = []
        for ratio in (F(A*B, C), F(A*C, B), F(B*C, A)):
            e = isqrt(int(ratio))+1
            while gcd(e, avoid) != 1:
                e += 1
            avoid *= e
            abc.append(e)
        a, b, c = abc
        roots += [a*b, a*c, b*c]
        A = isqrt(int(F(C**3)*l*j/m))
    roots.append(A)
    inv = lambda z: F(1, z*z)
    width = lambda z: inv(z-1)-inv(z)
    for i, m in zip((0, 3, 6), (3, 7, 3)):
        a, b, c, f = roots[i:i+4]
        assert W*a*b*c == lcm(D, *roots[:i+3])**2
        prices.append(W*(abs(a*b*c*inv(f)-m*inv(a))+a*b*c*width(f)+m*width(a)))
        W *= a*b*c
    z = sum(map(inv, roots))+width(roots[-1])/2
    assert max(prices) < 1 <= max(prices)*(D*D*z).denominator
    matches = 0
    for n in roots:
        assert inv(n) < z < inv(n-1)
        q2 = z/(z-inv(n))
        matches += (isqrt(q2.numerator)**2 == q2.numerator and
                    isqrt(q2.denominator)**2 == q2.denominator)
        z -= inv(n)
    print('X12: finite price > 1, matches:', matches)
    # Independent ordinary finite square prefixes: check clearing.
    count = 0
    for den in (50, 101, 147, 257):
        M, V, x = den, den, F(1, den)
        for _ in range(8):
            if not x or x == F(1, ceilroot(1/x)**2):
                break
            n, M, V = row(M, V)
            x -= F(1, n*n)
            assert x == F(V, M*M)
            count += 1
    print('X12: both signs blocked; other ordinary square rows:', count)


O = (8, 11, 16, 13, 16, 11, 8, 13)
SEED = 24292165005


def odd():
    b = SEED
    for i in range(17):
        a, r = O[i % 8], O[(i+1) % 8]
        n = (b+a-1)//a
        n += 1-n % 2
        assert n*a-b == r and gcd(b, a) == 1
        fee = gcd(r, (b % r)*(n % r))
        assert fee == (1 if i < 16 else 11)
        if i < 16:
            b *= n
    # O12: forward enumeration at 13 of both simple four-row choices per half lap.
    def block(x, start):
        for i in range(start, start+4):
            a, r = O[i], O[(i+1) % 8]
            assert x % 13 and (2*x+r) % 13
            if a == 13:
                return (x+r) % 13 == 0
            x = x*(x+r)*pow(a, -1, 169) % 169
        raise AssertionError
    for first in (4, 11):
        children = []
        for b in range(first, 169, 13):
            assert block(b, 0)
            y = b
            for i in range(3):
                y = y*(y+O[i+1])*pow(O[i], -1, 169) % 169
            assert (y+O[4]) % 13 == 0
            y = y*((y+O[4])//13) % 13
            if y % 13 in (6, 9):
                assert block(y, 4)
                children.append(b)
        assert len(children) == 2
        for unit in range(1, 13):
            assert len({unit*c % 169 for c in children}) == 2
    print('O12: distinct children; C2: 16 ordinary rows, then fee', fee)


def high():
    exps = [(3, 780), (25, 282), (1144, 60), (81, 230)] + [
            (1144, 60), (25, 282), (3, 780), (81, 230)]
    heads = [2**x*3**y if i % 2 == 0 else O[i]**x*17**y
             for i, (x, y) in enumerate(exps)]
    for i, a in enumerate(heads):
        r = heads[(i+1) % 8]
        assert gcd(a, r) == 1 and r < 2*a and a.bit_length() == 1240
        assert (a-O[i]) % (8*11*13) == 0
        c = heads[(i+2) % 8]
        p = 3 if i % 2 else 17
        assert r % p == 0 and pow(-a*c, (p-1)//2, p) == 1
        if i % 2:
            assert (a*c+1) % 8 == 0
    # D4 exterior comparison: the additive identity already fails at entry.
    V = 4*3*11*13*17
    U = 3*heads[0]*V+1
    for i, a in enumerate(heads):
        r = heads[(i+1) % 8]
        N = U+r*V
        assert gcd(U*N, 2*3*11*13*17) == 1 and a*N > U+r
        U, V = U*N, a*V**2
    # Independent D4 exterior pilot tests on the reference maps, not this loop.
    lag = 1
    for p, mu, period, d in [(197, 14, 16, 28), (8941, 17, 256, 8940),
                            (36469, 257, 624, 9117)]:
        m = p**3
        seen, B, i = {}, SEED % m, 0
        while (i % 8, B % p) not in seen:
            assert B % p
            seen[i % 8, B % p] = i, B
            B = B*(B+O[(i+1) % 8])*pow(O[i % 8], -1, m) % m
            i += 1
        j, x = seen[i % 8, B % p]
        assert (j, i-j) == (mu, period)
        # Displacement at x is divisible by p, so quadratic Taylor suffices mod p^3.
        a0, a1, a2 = x, 1, 0
        for t in range(j, i):
            c, r = pow(O[t % 8], -1, m), O[(t+1) % 8]
            a0, a1, a2 = (c*a0*(a0+r) % m, c*(2*a0+r)*a1 % m,
                          c*((2*a0+r)*a2+a1*a1) % m)
        assert (a0-x) % p == 0 and (a0-x) % (p*p)
        assert next(k for k in range(1, p) if pow(a1, k, p) == 1) == d
        y = 0
        for _ in range(d):
            y = (a0-x+y*(a1+a2*y)) % m
        assert y and y % (p*p) == 0
        lag = lcm(lag, period*d*p)
    assert lag == 121968310254178093655040
    print('D3 loop bits:', heads[0].bit_length(), 'D4 pilot cube lag:', lag)


if __name__ == '__main__':
    rational_tests()
    integral_tests()
    pell()
    separators()
    x12()
    odd()
    high()
    print('[EXACT COMPUTATION] R13-F PASS (finite checks only)')
