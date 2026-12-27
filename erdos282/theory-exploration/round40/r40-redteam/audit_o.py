# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check the CRT obstruction, short crossing arithmetic, and telescoped many-payment bound."""
from math import isqrt,gcd
from itertools import combinations,product
from random import Random
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
ps=[p for p in range(101,410) if all(p%t for t in range(2,isqrt(p)+1))]
for p,s in combinations(ps,2):
    u=p*(-pow(p,-1,s)%s)
    while u%3!=1:u+=p*s
    x=min(u,3*p*s-1-u)
    z=x if x<=p*s else 3*p*s-2*x-2
    assert p<=z<=p*s
    for a in range(z-3,z):
        for v in (1,3):
            if a+v>=z:
                assert gcd(a,a+v)>1 or gcd(p*s,a+v)>1
    for h in (1,2,3):
        if s>2*p**h:continue
        H=p**(h+1)
        t=3*H//4//p*p
        while (t%3,t%5)!=(1,2):t+=p
        assert H//2+10<t<H-10
        crosses=[(a,a+v) for a in range(t-3,t) for v in (1,3) if a+v>=t
                 and gcd(p,a*(a+v))==1 and gcd(a,a+v)==1]
        assert crosses==[(t-2,t+1)]
        assert [(v,d) for v,d in product((-1,1,3),range(5)) if (v*d*d-3)%5==0]==[(3,1),(3,4)]
        C['forced levels']+=1
    C['short pairs']+=1
for t in range(3):
    for i in range(2):t=t*(t+1)%3
    assert t==0
# Construct schedules backwards in an enlarged model using g*z < 2*a.
rng=Random(4003)
for i in range(10000):
    X=rng.choice([100,101,1009,10000])
    z=rng.choice([2,3,X-1,X,X**4]);Z=z
    total=L=0
    for _ in range(rng.randrange(1,12)):
        r=rng.randrange(1,5);l=rng.choice([0,0,0,0,1,2,7,50])
        p=rng.choice([X,X+3,2*X-1]);h=rng.randrange(1,4)
        s=2*p**h-1
        g=p**(h+1)*X**(2*r-2)
        a=max(g+1,g*z//2+1)
        # Work backwards by subtracting the full barrier and inverting a strict doubling.
        y=a
        for j in range(l+1):
            y=max(2,y-3*p*s+1)
            if j<l:y=max(2,y//2+1)
        if not l:y=max(y,X)
        z=y;total+=r;L+=l
    e=total-1-L+int(z<X)
    if e>=0:
        assert (max(z,X)-50)*2**(L+e)>=(max(Z,X)-50)*X**(2*e)
        C['nonnegative exponent']+=1
    else:
        assert (max(z,X)-50)*2**L*X**(-2*e)>=(max(Z,X)-50)*2**(-e)
    C['schedules']+=1
print(C)
