# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exhaust a complete weighted sieve period. Check losses and the
exception p|s on exact small trajectories (s=3)."""
from itertools import combinations
from math import gcd,prod,comb
from fractions import Fraction
if not __debug__:raise RuntimeError
P=[5,7,11,13,17]
N=prod(P)
def f(b):
    h=b*(b+3)
    return h*(h+8)
hits=[sum(f(i)%p==0 for p in P) for i in range(N)]
mass=sum(1<<(len(P)-j) for j in hits)
roots=[sum(f(i)%p==0 for i in range(p)) for p in P]
assert mass==prod(2*p-k for p,k in zip(P,roots))
for r in range(0,len(P)+1,2):
    s=sum(sum((-1)**k*comb(j,k)*(1<<(len(P)-k)) for k in range(r+1)) for j in hits)
    assert s>=mass
print('weighted',mass,'period',N,'counts',[hits.count(i) for i in range(6)])
checks=0
for a in range(2,60):
    for b in range(2*a+1,1400,2):
        if gcd(a,b)>1:continue
        d=(b//a+1)|1
        g=gcd(a*d-b,b*d)
        y=(a*d-b)//g;B=b*d//g
        loss=prod(p for p in [3]+P if b%p==0 and B%p)
        if loss>1:
            assert g%(loss*loss)==0 and 2*a>y*loss*loss
            checks+=1
assert checks
print('loss checks',checks)
b=6*prod(range(4,17,3))-3
for a in range(4,14,3):
    d=(b//a+1)|1
    assert a*d-b==a+3 and gcd(b*d,a+3)==1 and b%3==0
    b*=d
print('3 persists on a +3 run')
