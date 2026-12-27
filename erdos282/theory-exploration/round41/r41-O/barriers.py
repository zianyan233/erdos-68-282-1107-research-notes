# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Multiplicity of short barriers, forcing levels and repeated CRT levels, with no jump cap."""
from math import isqrt
from itertools import combinations
from collections import Counter
if not __debug__:raise RuntimeError()
for X in (500,1000,2000,4000,10000):
    ps=[p for p in range(X,5*X//4+1) if all(p%d for d in range(2,isqrt(p)+1))]
    C=Counter();F=Counter();L=Counter()
    for p in ps:
        for a in range(13*X*X//(20*p)+1,17*X*X//(20*p)):
            if a*p%15==7:F[a*p]+=1
    for p,q in combinations(ps,2):
        a=p*(-pow(p,-1,q)%q)
        while a%3!=1:a+=p*q
        x=min(a,3*p*q-1-a)
        z=x if x<=p*q else 3*p*q-2*x-2
        assert X<=z<=p*q and ((z%p==0 and (z+1)%q==0) or
                                (z%q==0 and (z+1)%p==0) or
                                (z%p==0 and (z+2)%q==0) or
                                (z%q==0 and (z+2)%p==0))
        C[z]+=1
        for i in range(1,min(X//12,11)):
            L[x+3*p*q*i]+=1
    assert max(C.values())<=8 and max(F.values())<=1 and max(L.values())<=9
    print('X',X,'k',len(ps),'pairs',sum(C.values()),'short',len(C),'forced',len(F),'periodic',len(L))
