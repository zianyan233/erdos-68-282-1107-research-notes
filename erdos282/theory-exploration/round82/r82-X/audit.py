# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


from math import gcd, isqrt
from fractions import Fraction as Q
from search import enumerate_hits


def check(P, Q0, n):
    r = P*n-Q0
    B = n*Q0
    u = (P*n)**2-Q0**2
    assert u*u-r**4 == 4*P*r*r*B
    m = 1 + isqrt((B*B-1)//u)
    assert (m-1)**2*u < B*B <= m*m*u
    g = gcd(B,m)
    s,w = B//g,m//g
    V = u*w*w-s*s
    assert V >= 0 and gcd(s,w) == 1
    assert (r**4*w*w-u*V) % s == 0
    K = (r**4*w*w-u*V)//s
    vals = [w*w,K*w*w+V*s]
    assert vals[1]*s == r**4*w**4-V**2
    for i in range(3,9):
        vals.append(K*vals[-1]+r**4*V*vals[-2])
        assert vals[-3]*vals[-1]-vals[-2]**2 == V**3*(-r**4*V)**(i-3)
    if u >= 10**6*P**2*r**8:
        assert V > 0 and vals[1] > 0
    if P == r == 1:
        assert s == K*u+4*g*V
        assert (u-2*K*g)**2-(K*K+4*V)*(2*g)**2 == 1
        assert V > 0 and all(gcd(V,v) == 1 for v in vals)
    return u, B, m, w, V


def direct():
    hits = []
    for a in range(5,100001):
        u,B,m,w,V = check(1,a,a+1)
        # Pure integer square test on the actual reduced post-m fraction.
        d2 = u*m*m-B*B
        d = isqrt(d2)
        if d and d*d == d2 and B*m % d == 0:
            N = B*m//d
            assert Q(1,a*a)-Q(1,(a+1)**2) == Q(1,m*m)+Q(1,N*N)
            hits.append((a,m,N,w))
    selected = [h[:4] for h in enumerate_hits(100) if h[0] <= 100000]
    assert sorted(selected) == sorted(h for h in hits if h[-1]<=100)
    print("ordinary endpoint checks", 99996, "two-term hits", hits)


def square():
    count = eq = large = 0
    for P in range(2,22):
        for r in range(1,P):
            for n in (*range(5,151),10**8+11,10**16+237,10**30+1291):
                q = P*n-r
                assert P*(n-1)<q<P*n
                u,B,m,w,V = check(P,q,n)
                count += 1
                eq += V == 0
                large += u >= 10**6*P**2*r**8
    print("strict square states", count, "equalities", eq, "large-u checks", large)


def signed_gap():
    # Actual hits and a cutoff along a polynomial progression of integer recurrences.
    cut = []
    for t in range(3,204,2):
        w = t*t-2
        V = w-2
        u = (w**3+w+6)//4
        s = t*(w*w-w+2)//2
        g = (w+1)*t*(w*w-2*w+5)//32
        K = -t*(t*t-5)//2
        B,m = (u*u-1)//4,g*w
        assert g*s == B and gcd(m,B) == g
        assert u*w*w-s*s == V and K*s == w*w-u*V
        assert (u-2*K*g)**2-(K*K+4*V)*(2*g)**2 == 1
        if (m-1)**2*u < B*B < m*m*u:
            cut.append(t)
    assert cut == list(range(3,16,2))
    print("polynomial family tested through 203; actual choices at", cut)


if __name__ == "__main__":
    assert __debug__
    direct()
    square()
    signed_gap()

