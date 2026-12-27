# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""True odd steps, short crossings, composite accounting and local transfer cases."""
from math import gcd,prod
from fractions import Fraction as F
from itertools import combinations,product
if not __debug__:raise RuntimeError
def step(a,b):
    d=(b//a+1)|1
    g=gcd(a*d-b,b*d)
    return (a*d-b)//g,b*d//g,g,d
rows=0
for a in range(2,61):
    for b in range(2*a+1,1100,2):
        if gcd(a,b)!=1:continue
        A,B,g,d=step(a,b)
        if A<=1:continue
        x,y,G,D=step(A,B)
        if x<=1:continue
        e=F(D*g*A,a*d*d)-1
        assert -F(2,d)<=e<0
        assert g==1 or 3*A<2*a
        rows+=1
print('strict recurrence rows',rows)
count=0
for p,q in combinations([5,7,11,13,17,19,23,29,31,37,41,43,47,53,59],2):
    # test the two orientations explicitly, avoiding same-base solutions
    x=min(t for t in range(1,3*p*q,3) if (t%p==0 and (t+1)%q==0) or (t%q==0 and (t+1)%p==0))
    h=x if x<=p*q else 3*p*q-2*x-2
    assert p<=h<=p*q
    for c in (1,3):
        for a in range(h-c,h):
            assert gcd(a+c,p*q)>1 or gcd(a,a+c)>1
    count+=1
print('short barriers',count)
# In worst-case contracting schedule each g=1 run credits the same gain R.
for b in range(15):
    h=F(31);R=F(3)
    for j in range(b):
        h=(h+R)*F(2,3)
    assert h+R<=F(31)*F(2,3)**b+3*R
# Optimize local factors by upper endpoint of admissible a_t; no O-errors.
count=0
for A,B,v,g,three in product(range(3,71),range(2,65),(3,5,7,9,11),(1,3,5,9),(0,1)):
    if v==3 and not three and g!=1:continue
    if v==3 and three and g==1:continue
    h=max(A,B)
    if v==3 and g==1:h=max(h,F(9*A,2))
    t=min(B,F(2*B,g))
    mu=1 if v==g==3 else F(9,10)
    assert F(A,v*B)*t<=F(2,9)*h*mu
    count+=1
print('local transfer upper-envelope cases',count)
