# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact small residue-model checks, not evidence for an asymptotic error rate."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, gcd


if not __debug__:
    raise RuntimeError("requires assertions")


def mask(w,n,m,p):
    # One fixed root 1, then two new roots n,m. Work only modulo p^2.
    pp = p*p
    x = (2+w) % pp
    if n % p and m % p:
        a = (x-1-pow(n*n,-1,pp)) % pp
        states = (x,(x-1) % pp,a,(a-pow(m*m,-1,pp)) % pp)
        return sum(1 << i for i,t in enumerate(states)
                   if t and t%p == 0 and all(u%p for j,u in enumerate(states) if i!=j))
    if n%p == 0 and n%pp and m%p and x%p and (x-1)%p:
        return 16
    if m%p == 0 and m%pp and n%p and x%p and (x-1)%p:
        if (x-1-pow(n*n,-1,p)) % p:
            return 32
    return 0


def vp(r,p):
    if not r:
        return 10**6
    x,y = r.numerator,r.denominator
    v = 0
    while not x%p:
        x//=p
        v+=1
    while not y%p:
        y//=p
        v-=1
    return v


def exact(w,n,m,p):
    # Lifts to rationals with independent valuation arithmetic.
    pp = p*p
    n+=pp
    m+=pp
    x = F(w+2+pp)
    y = x-1
    z = y-F(1,n*n)
    states = (x,y,z,z-F(1,m*m))
    orders = [vp(a,p) for a in states]
    roots = [vp(F(a),p) for a in (n,m)]
    if roots == [0,0]:
        return sum(1 << i for i in range(4) if orders == [int(t==i) for t in range(4)])
    if roots == [1,0] and orders == [0,0,-2,-2]:
        return 16
    if roots == [0,1] and orders == [0,0,0,-2]:
        return 32
    return 0


def residue_test():
    p = 7
    counts = Counter()
    for w,n,m in product(range(p*p),repeat=3):
        z = mask(w,n,m,p)
        assert z == exact(w,n,m,p)
        counts[z] += 1
    assert all(counts[2**i]>0 for i in range(6))
    return sorted(counts.items())


def mark_test():
    rows = 0
    for val,d,b,j in product(range(2,12),range(1,7),range(-4,5),range(1,9)):
        poly = [b]+[(-1)**i * i * val for i in range(1,d+1)]
        shifted = [sum(comb(i,k)*poly[i]*(-j)**(i-k) for i in range(k,d+1))
                   for k in range(d+1)]
        assert all(c%val==0 for c in shifted[1:])
        assert shifted[0]%val == b%val
        assert sum(c*j**i for i,c in enumerate(shifted)) == b
        rows += 1
    return rows


def moment_test():
    rows = 0
    for t,k in product(range(80),range(0,40,2)):
        trunc = sum(F(-1,2)**j * comb(t,j) for j in range(k+1))
        assert trunc >= F(1,2)**t
        rows += 1
    return rows


if __name__ == "__main__":
    print("mod 49 exact residue masks",residue_test())
    print("translated label tests; even moment tests",mark_test(),moment_test())
    print("PASS: finite identities only")

