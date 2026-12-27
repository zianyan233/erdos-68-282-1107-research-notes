# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exhaust truncated joint valuation laws by independent local CRT coordinates."""
from fractions import Fraction as F
from itertools import product
from math import prod
if not __debug__:raise RuntimeError('asserts required')
def v(n,p,h):
    k=0
    while k<h and n%p==0:k+=1;n//=p
    return k
def local(p,h):
    q=p**h
    counts={}
    for n in range(q):
        pair=v(n,p,h),v(n+2,p,h)
        counts[pair]=counts.get(pair,0)+1
    assert all(not a or not b for a,b in counts)
    def marginal(i):return F(1,p**i)*(1 if i==h else 1-F(1,p))
    for (a,b),count in counts.items():
        ratio=F(count,q)/(marginal(a)*marginal(b))
        assert ratio==(1-F(1,(p-1)**2) if a==b==0 else F(p,p-1))
    return [(p**a,p**b,F(c,q)) for (a,b),c in counts.items()]
if __name__=='__main__':
    P=[3,5,7,11]
    for p in P:
        for h in range(1,5):local(p,h)
    rows=[]
    for r in product(*(local(p,2) for p in P)):
        x,y,w=map(prod,zip(*r))
        rows.append((x,y,w))
    constant=prod((1-F(1,(p-1)**2))*(1-F(1,p*p)) for p in P)
    menu=[3,5,7,9,11,15,21,25,33,35,49,121]
    for idx in range(4096):
        D=[t for i,t in enumerate(menu) if (idx>>i)&1]
        a=b=F()
        for x,y,w in rows:
            if all(x%d for d in D):
                a+=w
                if all(y%d for d in D):b+=w
        assert b>=constant*a*a
    print('PASS: all 4096 finite families, local marginal ratios through level four; constant',constant)
