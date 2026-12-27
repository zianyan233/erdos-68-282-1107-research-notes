# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact interval packing of oriented CRT barriers vs third-hit counts.
D values are stress parameters, NOT the asymptotic choice from R44.
"""
from itertools import combinations
from math import isqrt
if not __debug__:raise RuntimeError()
def probe(X,D):
    P=[p for p in range(X,X*11//10+1) if all(p%i for i in range(2,isqrt(p)+1))]
    intervals=[]
    for p,s in combinations(P,2):
        L=3*p*s
        b=pow(p,-1,s)
        R=pow(p*s,-1,3)
        for d in range(8,D+1,3):
            a=p*((-d*b)%s)
            y=a+p*s*((2-a)*R%3)
            y=min(y,L-y-d)
            assert y%3==2 and ((y%p==0 and (y+d)%s==0) or (y%s==0 and (y+d)%p==0))
            intervals.append((y+d+4,y))
    intervals.sort()
    last=0;pack=third=0
    for end,y in intervals:
        if y>last:pack+=1;last=end
        if any(y < ((y//p)+1)*p < end-4 for p in P):third+=1
    print('X D k triples internal-third maximal-disjoint',X,D,len(P),len(intervals),third,pack)
for x in [500,2000,8000]:
    for d in (17,41):probe(x,d)
