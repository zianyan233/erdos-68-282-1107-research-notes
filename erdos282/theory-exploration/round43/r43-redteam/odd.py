# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Valuation and first-passage checks independent of the prime-assignment code."""
from math import gcd,prod
from collections import Counter
if not __debug__: raise RuntimeError()
C=Counter()
# Admissible reduced individual steps, not asserted to lie on infinite survivors.
for p in (3,5,7,11):
    for h in (1,2,3):
        H=p**(h+1)
        for b in (p**h,p**(h+1),p**h*(2*p+1)):
            for d in (p**(h-1),p**h,p**(h+1)):
                for a in range(2,4*H+1):
                    if gcd(a,b)>1:continue
                    r=a*d-b
                    if r<=0:continue
                    g=gcd(r,b*d)
                    out=b*d//g
                    C['exact products']+=1
                    if out%p**h:
                        assert g%H==0
                        C['loss']+=1
# Construct actual fresh choices via b=a*d-r, with r=2H, a>H and a odd.
for p in (5,7,11,13,17):
    for h in (2,3,4):
        H=p**(h+1)
        for t in range(1,120):
            a=H+2*t
            if a%p==0:continue
            d=3*p**h
            b=a*d-2*H
            assert gcd(a,b)==1 and b%2==1 and (d-2)*a<b<d*a
            g=gcd(2*H,b*d)
            assert g==H and (b*d//g)%p**h and b%p**h==0
            assert 2*H//g < 2*a/H
            C['actual loss to 2']+=1
# Gain and disjoint steps with large drawdowns and overshoots.
for start in (5,100,20003):
    path=[start]
    for j in range(60):
        a=path[-1]
        path += [2*a-1,a+1,2*a+1]
    spent=set()
    for j in range(1,30):
        T=(start+1)*4**j
        lo=next(i for i,a in enumerate(path) if 4*a>=T)
        hi=next(i for i,a in enumerate(path) if a>=T)
        assert 2*(path[hi]-path[lo])>T and path[hi]-path[lo]<2*T
        assert spent.isdisjoint(range(lo,hi))
        spent.update(range(lo,hi));C['disjoint']+=1
# Stage packing normalized by X^(h-1) (log X)^rho: check worst early tall stage.
for k in range(2,400):
    for j in range(k//2+1):
        paid=sum(l*(l-1) for l in range(k-j+1,k+1))
        if j<k//2: paid+=k*(k-j)*(k-j-1)
        assert 8*paid>=k**3
        C['stage profiles']+=1
assert C['loss']>0 and C['actual loss to 2']>0
print(C)
