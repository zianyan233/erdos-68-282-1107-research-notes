# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Cubic/quintic tests: exact removal of all factors supported on +-s."""
from fractions import Fraction as F
from collections import Counter
from math import gcd
if not __debug__:raise RuntimeError()
def val(poly,x):
    a=F(0)
    for u in poly[::-1]:a=a*x+u
    return a
def strip(poly,x):
    n=0
    while val(poly,x)==0:
        p=poly.copy()
        for i in range(len(p)-1,0,-1):p[i-1]+=p[i]*x
        assert p[0]==0
        poly=p[1:];n+=1
    return n,poly
def residual(h,s,kind):
    # 4h^2 K at X=n or 4h^4 K at X=n/2
    if kind==3:P=[h*h*s*s,-2*s*h*h,h*h,4*s]
    else:P=[h**4*s*s,2*s*h**4,h**4,-64*s*h*h,0,256*s]
    a,Q=strip(P,s);b,T=strip(Q,-s)
    assert len(T)>1
    assert val(T,-s) and val(T,s)
    if kind==3:assert a==0 and b==(s==h)
    for t in (9,23):
        S=t**2-s**2
        assert val(T,t)*(t-s)**a*(t+s)**b==val(P,t)
        H=F(t*t,h) if kind==3 else 8*t**3/(h*h)-t
        assert val(P,t)==h**(kind-1)*(4*s*H*H/t+(t-s)**2)
    return a,b
vals=[F(a,b) for b in range(1,17) for a in range(1,2*b) if gcd(a,b)==1]
for d in (3,5):
    c=Counter(residual(h,s,d) for h in vals for s in vals)
    print('PASS degree, stripped multiplicities',d,sorted(c.items()))
