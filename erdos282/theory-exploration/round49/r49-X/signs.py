# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""A finite test of complementary ranges for signs of -(A+1/n^2); not an asymptotic estimate."""
from math import isqrt,gcd
from collections import Counter
from fractions import Fraction as F
if not __debug__:raise RuntimeError()
def sf(x):
    for i in range(2,isqrt(x)+1):
        if i*i>x:break
        while x%(i*i)==0:x//=i*i
    return x
P=[p for p in range(3,5000,2) if all(p%i for i in range(2,isqrt(p)+1))]
C=Counter()
for a,b in [(1,1),(1,25),(2,9),(13,17),(25,49)]:
    ts=[b*(a*n*n+b) for n in range(100,200)]
    bins=Counter(sf(t) for t in ts)
    C['distinct per sample summed']+=len(bins)
    C['coincident ordered pairs']+=sum(k*(k-1) for k in bins.values())
    for p in P:
        Q={i*i%p for i in range(1,p)}
        if a*b%p==0:continue
        fn=lambda t:-1 if -t%p not in Q else 1
        for n,t in enumerate(ts,100):
            if t*n%p==0:continue
            z=F(a,b)+F(1,n*n)
            assert fn(t)==fn(z.numerator*z.denominator)
            C['equivalent signs']+=1
        if p>101:continue
        z=[b*(a*n*n+b)%p for n in range(p)]
        assert abs(sum(fn(t) for t in z if t))==1
        C['complete means']+=1
print(C)
