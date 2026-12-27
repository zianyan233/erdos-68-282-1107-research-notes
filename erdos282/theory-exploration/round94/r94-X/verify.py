# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Exact integer checks for the two branches of R94-X."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, isqrt


def square(x):
    return isqrt(x)**2 == x


def times(x, y, rad):
    # (x0 + x1 sqrt(rad)) (y0 + y1 sqrt(rad)), either choice of sign.
    return x[0]*y[0]+x[1]*y[1]*rad, x[0]*y[1]+x[1]*y[0]


def root(B, A):
    return 1+isqrt((B-1)//A)


def scan():
    counts = Counter()
    for n in range(5, 50):
        for A in range(1, 45):
            for C in range(1, A*(2*n-1)):
                if gcd(A, C) > 1:
                    continue
                B = A*n*n-C
                m = root(B*n*n, C)
                W = C*m*m-B*n*n
                if not W:
                    continue
                pair = square(A*W)
                triple = square(A*W*B*C)
                if not pair and not triple:
                    continue
                z = root(B*n*n*m*m, W)
                V = W*z*z-B*n*n*m*m
                if not V:
                    continue
                w = root(B*n*n*m*m*z*z, V)
                assert n < m < z < w
                R = Q(A, B)
                S = R - Q(1, n*n)
                U = S - Q(1, m*m)
                assert U - Q(1, z*z) == Q(V, B*n*n*m*m*z*z)
                assert pair == square((R*U).numerator*(R*U).denominator)
                assert triple == square((R*S*U).numerator*(R*S*U).denominator)
                x = 2*A*n*n-C  # 2X
                t = n*n*A*B    # T²
                y = m*m*A*C    # Y²
                P = C*C-4*A*W
                assert x*x-C*C == 4*t and x*x-P == 4*y
                adj = square(A*C)
                if pair:
                    D = isqrt(A*W)
                    E = 2*D*z-m*x
                    # (3) after clearing (2T + 2X), with De = Dz - mT
                    assert times((x, 2), (E-2*D*z, 2*m), t) == (-m*C*C, 0)
                    i = C**3-16*A*E*E
                    assert i or adj
                    counts[2, adj] += 1
                if triple:
                    F = isqrt(A*B*C*W)*z
                    G = 8*F-4*n*B*x
                    assert G*G % B == 0
                    # (5) after dividing out sqrt(A/B) and multiplying by
                    # 2(Y+X); sqrt(ABCW)e=F-nBY.
                    assert times((x, 2), (G-8*F, 8*n*B), y) == (-4*n*B*P, 0)
                    i = A*G*G//B-P*P
                    assert i or adj or square(A*B)
                    counts[3, adj] += 1
    assert counts[2, False] > 100 and counts[3, False] >= 1
    print("relations at positive four-root inputs (length, adjacent)", dict(counts))


def margins():
    h = lambda t: 1/(t-1)-1
    f = lambda t: 6*h(t)+8-2*t+2*t*t-2*t**3
    g = lambda t: 8*h(t)+8+2*t-2*t**3
    assert f(Q("1.83041485")) > 0 > f(Q("1.83041486"))
    assert g(Q("1.86516155")) > 0 > g(Q("1.86516156"))
    t = Q("1.83")
    a = Q(".410")
    assert 2*h(t) < a
    assert 3*a+8-2*t+2*t*t-2*t**3 < Q(".011")
    assert max(3*a+16-10*t, 3*a+12-4*t-2*t*t,
               3*a+4+2*t+4*t*t-4*t**3) < Q("-.78")
    t = Q("1.865")
    a = Q(".313")
    assert 2*h(t) < a
    assert 4*a+8+2*t-2*t**3 < Q(".009")
    assert max(4*a+12-4*t+2*t*t-2*t**3, 4*a+20-12*t,
               4*a+8+6*t-6*t*t, 4*a+8+4*t*t-4*t**3) < Q("-.22")
    print("thresholds and all absolute power margins OK")


if __name__ == "__main__":
    margins()
    scan()
