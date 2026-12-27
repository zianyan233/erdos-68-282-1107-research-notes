# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Independent integer checks for R93-X."""
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, log


def ceiling(B, A):
    return isqrt((B-1)//A)+1


def scan(M):
    ct = Counter()
    for a in range(1, M+1):
        for n in range(5, 2*M+1):
            for b in range(1, isqrt(a*a*(2*n-1)-1)+1):
                if gcd(a, b) != 1:
                    continue
                A, B = a*a, (a*n-b)*(a*n+b)
                assert gcd(A, B) == 1 and ceiling(B, A) == n
                C = A*n*n-B
                m = ceiling(B*n*n, C)
                U = C*m*m-B*n*n
                if not U:
                    continue
                ct["pairs"] += 1
                k = a*n*n-b*m
                L = b*b-2*a*k
                assert U == k*k+n*n*L
                if L == 0:
                    assert a == 1 and b % 2 == 0
                    assert U == (b*b//2)**2
                c = isqrt(U)
                if c*c != U:
                    continue
                z = ceiling(B*n*n*m*m, U)
                V = U*z*z-B*n*n*m*m
                if not V:
                    continue
                ct["triples"] += 1
                ct["nonsquare"] += isqrt(B)**2 != B
                ct["raw cancellation"] += gcd(B*n*n, C) > 1 or gcd(B*n*n*m*m, U) > 1
                K = b*m*m-c*z
                l = c*c-2*b*K
                assert V == K*K+m*m*l
                G = (4*a*a*l+L*L)//b
                assert G*b == 4*a*a*l+L*L
                assert (G-b**3) % a == 0
                T = (G*G-L**3)//a
                assert a*T == G*G-L**3
                if not T:
                    ct["zero cusp"] += 1
                    assert L >= 0
                    x = isqrt(L)
                    assert x*x == L and abs(G) == x**3
                    if x:
                        assert gcd(x, a) == 1
                        assert ((b if G > 0 else -b)-x) % (a*a) == 0
                if not L:
                    assert m > (b//2)**3
    print(dict(ct))
    assert ct["triples"] > 100 and ct["nonsquare"] > 100 and ct["raw cancellation"]


def brackets():
    h = lambda q: 1/(q-1)-1
    d = lambda q: 2+2*q-2*q*q
    f = lambda q: 2*h(q)+d(q)
    g = lambda q: 5*h(q)+4+2*q*(d(q)-1)
    t = F("1.7492")
    assert f(F("1.7548")) > 0 > f(F("1.7549"))
    assert g(t) > 0 > g(F("1.7493"))
    assert all(v < 0 for v in [5*h(t)+3*d(t),
                              5*h(t)+4+t*(10-8*t), 5*h(t)+20-14*t,
                              4-2*t+d(t), (2+h(t))*(4-2*t)-2])
    lo, hi = F("1.7548"), F("1.7549")
    for _ in range(80):
        mid = (hi+lo)/2
        if f(mid) > 0:
            lo = mid
        else:
            hi = mid
    return float(lo)


def sharp(t):
    # Fast dyadic approximation to the scaling exponent; the proof itself
    # uses real powers. All checks of the actual chosen roots are exact.
    h = 1/(t-1)-1
    v = h+2-t
    for j in [32, 125, 700, 2400]:
        r = 1 << j
        a, b = 1 << int((2*j+1)*h/v), 2*r*r+1
        x = 1 << int((2*j+1)/v)
        n = x+(r*pow(a, -1, b)-x) % b
        m, rem = divmod(2*a*a*n*n-b*b+1, 2*a*b)
        A, B = a*a, (a*n)**2-b*b
        assert not rem and gcd(A, B) == 1
        assert (a*n-1)**2 < B < (a*n)**2
        assert ceiling(B, A) == n
        C = A*n*n-B
        assert C == b*b and ceiling(B*n*n, C) == m
        U = C*m*m-B*n*n
        assert 0 < U == n*n + ((b*b-1)//(2*a))**2
        z = ceiling(B*n*n*m*m, U)
        assert b*b-2*a*(a*n*n-b*m) == 1
        print("sharp local j", j, "log ratios", log(m)/log(n), log(z)/log(m))
    assert abs(log(m)/log(n)-t) < 0.001 and abs(log(z)/log(m)-t) < 0.001


if __name__ == "__main__":
    sharp(brackets())
    scan(42)
