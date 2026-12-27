# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite checks for report.md. Standard library, no file I/O."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod

if not __debug__:
    raise SystemExit("Run without -O: checks use assertions.")


def oddceil(q):
    n = -(-q.numerator // q.denominator)
    return n + 1 - n % 2


def odd_tests():
    count = clipped = cancels = 0
    for b0 in range(3, 102, 2):
        for a0 in range(1, b0):
            if gcd(a0, b0) != 1:
                continue
            a, b, prev, G, P, C = a0, b0, 1, 1, 1, F(1)
            for _ in range(10):
                n0 = oddceil(F(b, a))
                n = max(prev + 2, n0)
                e = a*n - b
                assert n > prev and e >= 0 and b % 2
                count += 1
                clipped += n != n0
                assert (e < 2*a) == (n == n0)
                if not e:
                    assert a == 1 and n == b
                    break
                assert e != a
                g = gcd(e, b*n)
                cancels += g > 1
                assert g % 2 and (e//g - a) % 2
                nxt = max(n+2, oddceil(F(b*n, e)))
                assert nxt == max(n+2, oddceil(F(a*n*n, e)-n))
                assert (nxt > n*n-n+1) == ((a-e)*n*n > e)
                if n >= 5 and n == n0:
                    assert F(b*n, e) > n
                C *= F(a, e)
                P *= n
                G *= g
                a, b, prev = e//g, b*n//g, n
                assert C == F(a0, a*G) and b*G == b0*P
                if b.bit_length() > 3000:
                    break
    assert clipped and cancels
    print("odd: steps, strict overrides, g>1:", count, clipped, cancels)


def telescopes():
    # Check a complete residue class and the five-letter return.
    for j in range(17):
        b = 8+17*j
        assert b*(b+1) % 289 == 72
    letters = (1, 1, 17, 1, 1)
    for b0 in (8, 144, 280):
        b, seq, ds, total = b0, [], [], F()
        for i in range(11):
            a, h = letters[i % 5], letters[(i+1) % 5]
            if i % 5 == 0:
                assert b % 17 == 8
            n, rem = divmod(b+h, a)
            assert not rem and n % 8 == 1 and gcd(h, b*n) == 1
            seq.append(n)
            ds.append(F(h, a))
            total += F(1, n)
            b *= n
            assert total + F(h, b) == F(1, b0)
        assert prod(ds[:5]) == 1
        # Lcm carries and exact block ratios on a rational infinite series.
        tail, ell, old = F(1, b0), 1, 1
        for n, nxt, d in zip(seq, seq[1:], ds):
            before, prev = tail, ell
            ell = lcm(prev, n)
            tail -= F(1, n)
            assert ell*tail/(prev*before) == d/gcd(prev, n)
            carry = b0*ell*tail
            assert carry == (ell//prev)*old - b0*(ell//n)
            if n >= seq[2]:
                assert carry == round(F(b0*ell, nxt))
            old = carry
        for n, m, d, f in zip(seq, seq[1:], ds, ds[1:]):
            assert m > n and m == n*n/d - n + f
    n, total = 6, F()
    for _ in range(10):
        total += F(1, n)
        n = n*n//2 - n + 2
        assert total + F(1, n-2) == F(1, 4)
    print("telescopes: period 5, three seeds; constant 1/2: OK")


def check_word(xs):
    r = F()
    for x in reversed(xs):
        r += F(1, x*x)
        assert F(1, x*x) <= r < F(1, (x-1)**2)
    assert all(x < y for x, y in zip(xs, xs[1:]))
    return r


def cubic(k, t, u):
    assert t*t+1 == 26*u*u
    seed, ds = t, []
    for _ in range(k):
        d = 4*t*t+3
        ds.append(d)
        t, u = t*d, u*(4*t*t+1)
    z, L = t, 4*t*t+3
    b, g = z*L, 2*u*(4*z*z+1)
    assert 2*(b*b+1) == 13*g*g
    xs = [3**(k-i-1)*d for i, d in enumerate(ds)] + [6*z, g, g*b]
    r = check_word(xs)
    C = 9**k
    P = F(36*C*b*b)*r
    assert P.denominator == 1
    P = P.numerator
    D = prod(ds)
    assert b == seed*D*L and gcd(P, D*D) == D
    assert (P-243*C) % seed == (P-234*C) % L == 0
    for d in ds:
        assert (P-81*C*d) % (d*d) == 0
    assert gcd(P, 36*C*b*b) <= 36*C*(243*C)**2*(234*C)**2*D
    assert (6*3**k*b)**2 % r.denominator == 0
    if k == 1 and seed == 5:
        assert r.denominator == 104335256760414300


def families():
    t, u = 5, 1
    for j in range(5):
        for k in range(2 if j == 0 else 8):
            cubic(k, t, u)
        t, u = 51*t+260*u, 10*t+51*u
    for R in range(3, 10):
        # A factor 5 is removed even at the literal dyadic cap.
        xs = [5]
        while len(xs) < R-1:
            xs.append(xs[-1]**2)
        L = xs[-1]
        for j in range(1, 6):
            q = 25*(L+j)+7
            r = check_word(xs + [L*q])
            assert r.denominator % (q*q) == 0
            assert (L*q//5)**2 % r.denominator == 0
    print("cubic ladder: 34 words; dense family: 35 samples: OK")


def cones():
    w, y, c, z = 1002486, 1448398, 55331, 1190582
    B, n = c+z, w+y+z
    theta = F(B, n)
    assert theta == F(1245913, 3641466) and 3*w == 2*(c+y)
    assert 3*(c+y) < 2*n and 4*w > 3*B
    A, H = 2*(B-w), 2*(w+z-y)
    assert min(A+H, H+c) >= B
    print("R   cone min    pair cap     lifted ray      prefix")
    for R in range(3, 81):
        L = R-1
        wt = [0]+[2**(L-i) for i in range(1, L+1)]
        lam = [F() for _ in range(L+1)]
        for i in range(1, L+1, 2):
            lam[i] = F(wt[min(i+1, L)], 2)
        for j in range(1, L+1):
            assert 2*(lam[j]+lam[j-1]) <= wt[j]
            assert lam[j]+lam[j-1] <= wt[j]
            assert lam[j]+sum(lam[j+1:]) <= 2*wt[j]
        loss = [F()] + [F(int(i % 2 == 0 or i == L), 2)
                        for i in range(1, L+1)] + [F()]
        m, last = F(1), F()
        for i in range(1, L+1):
            assert 2*(loss[i]+loss[i+1]) >= 1
            x = m-loss[i]
            assert 2*x >= 3*last
            last, m = x, m+x
        assert m == 2**L-sum(lam) and 2*m >= 3*last
        pair = 1/m
        h, last = F(1), F()
        for _ in range(R-3):
            x = h-F(1, 2)
            assert 2*x >= 3*last
            last, h = x, h+x
        assert h == F(2**(R-3)+1, 2)
        assert 2*h*w >= 3*B*last
        lifted, prefix = theta/h, 3*F(2, 3)**R
        assert F(1, 2**L) < pair <= lifted < prefix
        if R <= 8:
            print(R, F(1, 2**L), pair, lifted, prefix)
    print("pair primal/dual and terminal interface arithmetic: R=3..80")


def inert():
    r, prev, xs, free = F(1, 3), 0, [], []
    for i in range(1, 17):
        x = max(prev+1, 1+isqrt((r.denominator-1)//r.numerator))
        xs.append(x)
        r -= F(1, x*x)
        assert r > 0
        if i == 9:
            assert r == F(6528073355352461938177,
                          424594887903818740281781489141947299544299873193026842805000)
        if r.denominator % 3:
            free.append(i)
        prev = x
    assert xs[:9] == [2, 4, 7, 49, 340, 6153, 362275, 234314697, 4303312007019]
    assert free == list(range(9, 16))
    for i in free:
        prefix = xs[:i]
        U = lcm(*prefix)
        while U % 3 == 0:
            U //= 3
        # Stronger than (14): the entire 3-free part of the prefix lcm.
        assert prod(prefix) % (27*U) == 0
    assert [i for i, x in enumerate(xs, 1) if not x % 3] == [6, 8, 9, 16]
    for j in range(6, 61):
        r = check_word([3, 6, 12, 2**j])
        assert r.denominator == 3*2**(2*j)
        r = check_word([3, 6, 12, 2**j, 2**(2*j), 2**(4*j)])
        assert r.denominator == 3*2**(8*j)
    print("1/3: 3-free after steps", free, "; debt back at 16; mixed controls: 110 words")


if __name__ == "__main__":
    odd_tests()
    telescopes()
    families()
    cones()
    inert()
