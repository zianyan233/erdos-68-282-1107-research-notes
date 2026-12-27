# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test each landing locally, multiplicities across bands and both low-peak escape alternatives."""
from math import gcd,isqrt
from itertools import combinations,product
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter();seen=Counter()
def inspect(p,s,z):
    assert p<=z
    for v in (1,3):
        for a in range(z-v,z):
            assert gcd(a,a+v)>1 or gcd(a+v,p*s)>1
    seen[z]+=1
    C['barriers']+=1
for X in (200,400,800,1600,3200):
    ps=[p for p in range(X,2*X) if all(p%d for d in range(2,isqrt(p)+1))]
    for p,s in combinations(ps,2):
        # Recover the smaller reflected solution by enumerating both orderings.
        xs=[]
        for a,b in ((p,s),(s,p)):
            x=a*(-pow(a,-1,b)%b)
            x+=a*b*((1-x)*pow(a*b,-1,3)%3)
            xs.append(x)
        x=min(xs)
        assert sum(xs)==3*p*s-1
        z=x if x<=p*s else 3*p*s-2*x-2
        assert p<=z<=p*s<=2*p*p
        inspect(p,s,z)
        if s*4<=5*X:
            assert z<2*X*X
            for j in range(1,X//20+1):
                t=x+3*p*s*j
                assert 2*(t+1)<X**3
                inspect(p,s,t)
    for p in ps:
        if p*4>5*X:continue
        for k in range(13*X**2//(20*p)+1,17*X**2//(20*p)):
            T=p*k
            if T%15!=7:continue
            seen[T]+=1;C['forcing']+=1
            opts=[]
            for j in (1,3):
                for a in range(T-j,T):
                    if gcd(a,a+j)==gcd(p,a*(a+j))==1:opts.append((a,a+j))
            assert opts==[(T-2,T+1)]
            assert {v for v in (-1,1,3) for d in range(5) if (v*d*d-3)%5==0}=={3}
            for b in range(3):
                w=b
                for _ in range(2):w=w*(w+1)%3
                assert w==0
assert max(seen.values())<=3*3*2+3
print(C,'distinct levels',len(seen),'peak',max(seen.values()))
for v in range(5,250,2):assert v+1<=3*(v-3)
for k in range(2,1001):
    assert sum(m*m for m in range(k,k-k//2,-1))*8>=k**3
print('stage sums',999)
