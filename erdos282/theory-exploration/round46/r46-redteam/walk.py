# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite-state experiment: independent transition counts via convolution on the residue circle."""
from fractions import Fraction as F
from collections import Counter
from math import gcd
if not __debug__:raise RuntimeError()
C=Counter()
for p in [3,5,7,11,13,19,29,41,61,97]:
    inc=Counter(pow(t,2,p) for t in range(1,p))
    # V[j][x] = number of j-hit words arriving at x from 0. Retain earlier zero visits.
    V=[1]+[0]*(p-1)
    err=[F(0) for _ in range(p)]
    for j in range(1,2*p+1):
        V=[sum(w*V[(x+a)%p] for a,w in inc.items()) for x in range(p)]
        assert sum(V)==(p-1)**j
        for x in range(p):
            err[x]+=F(V[x],(p-1)**j)-F(1,p)
            assert abs(err[x])<=F(7,p) or p==3
            C['walk checks']+=1
for p in (2,3,5,7,11):
    for j in range(1,6):
        n=p**j
        c=Counter(pow(u,-2,n) for u in range(1,n) if u%p)
        assert max(c.values())<=(4 if p==2 else 2)
        assert max(c.values())*n<=8*sum(c.values())
        C['unit checks']+=1
# For a killed process E T: track counts of live residue words, including pre-hit zeros.
for p in (3,5,7,11):
    r=p*p
    w=[1]+[0]*(p-1)
    hits=F(0);zero=F(0)
    for i in range(1,r+1):
        old=w
        w=[(p*p-p)*old[x]+sum(old[(x+u*u)%p] for u in range(1,p)) for x in range(p)]
        hits+=F(sum(old)*(p-1),p**(2*i))
        zero+=F(w[0]-(p*p-p)*old[0],p**(2*i))
    assert hits==(p-1)*(1-F(p*p-1,p*p)**r)
    assert abs(zero-hits/p)<=F(7,p)
    C['stopped processes']+=1
print(C)
