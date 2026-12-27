# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""R92-X exact arithmetic stress test, using no previous-round code."""
from math import gcd, isqrt
from fractions import Fraction as F
from collections import Counter


def root(r):
    # ceil(sqrt(1/r)) with exact equality retained.
    return 1 + isqrt((r.denominator - 1)//r.numerator)


def square(r):
    a = isqrt(r.numerator)
    b = isqrt(r.denominator)
    if a*a == r.numerator and b*b == r.denominator:
        return a, b
    return None


def check(a, b, n, m, z):
    R = F(a*a, b*b)
    R1 = R - F(1, n*n)
    R2 = R1 - F(1, m*m)
    R3 = R2 - F(1, z*z)
    assert R3 > 0
    w = root(R3)
    assert (n, m, z) == tuple(map(root, (R, R1, R2)))
    assert all(F(1, j*j) <= r < F(1, (j-1)**2)
               for r, j in zip((R, R1, R2, R3), (n, m, z, w)))
    (A, B), (c, d) = square(R1), square(R2)
    e, f, h = n-F(b, a), m-F(B, A), z-F(d, c)

    def cut(a, b, n, A, B, m, e, f):
        g = gcd(n, b)
        p, q = (a*n-b)//g, (a*n+b)//g
        H = gcd(p, q)
        assert H in (1, 2)
        x, y = isqrt(p//H), isqrt(q//H)
        assert p == H*x*x and q == H*y*y and gcd(x, y) == 1
        assert 0 < x < y and gcd(x, a) == 1
        u = gcd(g, H*x*y)
        assert u*A == H*x*y and b*n == B*g*u
        assert 4*a*u*B == g*H*H*(y**4-x**4)
        K = 4*a*H*x*m-g*H**2*y**3
        J = (K**2+g*g*H**4*x**6)//a
        assert K*y == 4*a*u*(A*m-B)-g*H**2*x**4
        assert J*a == K**2+g*g*H**4*x**6
        assert K % (H*H) == 0 and J % (2*H**3) == 0
        t = e*x/(4*f*y)
        S = (4*f/e-F(x, y))**2
        assert K == 4*H*x*a*f*(1-t)
        assert J == H*a*a*e**3*(1+S)/g
        return g, H, u, x, y, K, J, t, S

    g, H, u, x, y, K, J, t, S = cut(a, b, n, A, B, m, e, f)
    G, L, U, X, Y, k, j, T, s = cut(A, B, m, c, d, z, f, h)
    Z = 4*j*H*G*L*a*x-K*G**2*L**4*X**4
    assert Z % (H**2*L**4) == 0
    assert Z*X**2 == j*(g//u)*H**3*x**5 + K*k**2
    assert Z == 4*H*L**2*a*A*A*x*f**3*(t+s)
    I = F(4*u*u*Z*Z-J*j*G*H*L**3*K*x**3, 4*H**4*L**6)
    assert I.denominator == 1
    r = (t+s)**2-t**2*(1+S)*(1+s)*(1-t)
    assert I == 16*a**7*(2*n-e)**2*e**3*f**6*r/(H**3*L**2*g**5*u**2)
    assert gcd(x, K) <= g*H**2 and gcd(x, A*m-B) <= u
    assert gcd(x, Z) <= gcd(x, K)*L*L*gcd(x, A*m-B)**2
    assert I or x <= 32*g**4
    return (H, L), (I > 0)-(I < 0), x, g


def scan(limit):
    # d0 parametrizes R only; direct next two square tests use raw integers.
    tags = Counter()
    signs = Counter()
    xmax, gmax = 0, 0
    for a in range(2, limit+1):
        for d0 in range(1, a):
            if gcd(a, d0) != 1:
                continue
            for n in range(5, limit+1):
                b = a*n-d0
                d1 = a*a*n*n-b*b
                v = isqrt(d1)
                if v*v != d1:
                    continue
                m = (b*n+v-1)//v
                d2 = d1*m*m-(b*n)**2
                u = isqrt(d2)
                if not u or u*u != d2:
                    continue
                z = (b*n*m+u-1)//u
                if z*u == b*n*m:
                    continue
                tag, sign, x, g = check(a, b, n, m, z)
                tags[tag] += 1
                signs[sign] += 1
                xmax = max(xmax, x)
                gmax = max(gmax, g)
    print("triples", sum(tags.values()), "H pairs", dict(tags),
          "I signs", dict(signs), "max x,g", xmax, gmax)
    assert sum(tags.values()) > 20 and xmax > 1 and gmax > 1


def margins():
    e, a, theta = map(F, ("0.33", "0.504", "1.665"))
    assert theta*(1+a) > 2+a
    lo = 2*a/3
    hi = (3+lo)/2
    assert lo == F("0.336") and hi == F("1.668")
    assert 3*theta*e > 2*a
    assert (2*e-a)/2 > 4*(2*a-3*e)
    t = e+(1+e)/2-lo*hi
    S = 2*(theta*e-lo)
    h = 7*a+2-3*e-6*theta*e
    assert t > F("0.434") and S > F("0.426")
    assert theta*S > F("0.709") and h < F("1.242")
    assert min(2*theta*S, 2*t+min(S, t), t+theta*F("0.878"))-h > F("0.05")
    assert 7*a+15-4*theta**3 < F("0.07")
    p = lambda t: 4*t**3-15-7*(1/(t-1)-1)
    l, r = F("1.6662"), F("1.6663")
    assert p(l) < 0 < p(r)
    for _ in range(40):
        mid = (l+r)/2
        if p(mid) > 0:
            r = mid
        else:
            l = mid
    print("rational exponent margins OK; threshold bracket", float(l), float(r))


if __name__ == "__main__":
    margins()
    scan(260)
