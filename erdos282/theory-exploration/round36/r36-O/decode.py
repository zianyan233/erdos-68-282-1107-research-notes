# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Decode barrier on actual three-step paths; primality unnecessary for the identity."""
from math import gcd
from collections import Counter
if not __debug__:raise RuntimeError()
def step(a,b):
    d=b//a+1
    d+=1-d%2
    g=gcd(a*d-b,b*d)
    return (a*d-b)//g,b*d//g,d,g
C=Counter()
for a in range(4,105):
    for b in range(6*a+3,60*a,6):
        if gcd(a,b)>1:continue
        x,B,p,g=step(a,b)
        if g!=1 or x<=1:continue
        y,E,d,G=step(x,B)
        if G!=3 or y<=1:continue
        z,_,s,G2=step(y,E)
        if G2!=1:continue
        r=d//3
        if gcd(p*r,3)>1 or gcd(p,r)>1 or gcd(x*y,p)>1:continue
        assert y%p==x*r%p
        j=(-x*pow(y,-1,p))%p
        while r*j%3!=1:j+=p
        Y=r*j
        assert (Y+1)%p==0 and Y%3==1
        X=min(Y,3*p*r-1-Y)
        h=X if X<=p*r else 3*p*r-2*X-2
        delta=1 if Y==X else 2
        e=j-delta*p
        assert abs(e)*r<=p*r-h+1
        f,rem=divmod(e*y+x,p)
        assert not rem and gcd(f,y)==1
        assert (x**3*(a-f)**2+3*z*f**4)%y==0
        C['heads']+=1;C['orientation '+str(delta)]+=1
        C['within 10 percent']+=int(10*h>=9*p*r)
print(C)
assert C['heads']>100
