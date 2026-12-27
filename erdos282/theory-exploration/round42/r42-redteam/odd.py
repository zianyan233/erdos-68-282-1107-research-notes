# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite-interval checks for progression steps, endpoint losses and many clustered triggers."""
from fractions import Fraction as F
from collections import Counter
from itertools import combinations,product
from math import gcd,prod
if not __debug__:raise RuntimeError()
C=Counter()
for m,ps in [(9,[11,13,17,19]),(14,[17,19,23,29]),(23,[29,31,37,41])]:
    G=max(ps)**4+2
    # Count actual levels, without assuming independence of assignments.
    for start in (5,10**65+79):
        A={i for i in range(1,m-2) if i%3==1}
        B={i for i in range(1,m-2) if i%3==2}
        counts=Counter()
        for x in range(start+1+(-(start+1))%3,start+G+1,3):
            v=sum(x%p in A for p in ps)*sum(x%p in B for p in ps)
            counts[v]+=1
        mu=sum(x*y for x,y in counts.items());sec=sum(x*x*y for x,y in counts.items())
        hit=sum(y for x,y in counts.items() if x)
        assert sum(counts.values()) in (G//3,G//3+1)
        W=sum(F(1,p) for p in ps)
        V=sum(F(1,p*q) for p,q in combinations(ps,2))
        T=2*G*V*len(A)*len(B)/3
        assert abs(mu-T)<=len(ps)*(len(ps)-1)*len(A)*len(B)
        assert mu**2<=hit*sec and sec<=4*T*(1+W*m)**2
        C['finite intervals']+=1;C['levels with triggers']+=hit
# Sieve over progression indices versus direct enumeration. Exclude factors of the step.
for step in (3*11*17,3*1009*10007,3*11**5*43**3):
    for a in (0,7,10**108+73):
        tests=[(2,-1001),(4,3),(7,-1003)]
        for p in (11,13,17,19,23,31,37,41,43,47,53):
            if step%p==0:C['skipped']+=1;continue
            offsets=[j for j,b in tests if pow(b,(p-1)//2,p)==p-1]
            indices={t for t in range(p) if any((a+t*step-j)%p==0 for j in offsets)}
            assert len(indices)==len(offsets)
            C['index periods']+=1
print(C)
