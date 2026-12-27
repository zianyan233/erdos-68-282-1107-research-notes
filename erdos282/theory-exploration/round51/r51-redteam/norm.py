# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check simultaneous exception algebra and the actual count-exponent budgets."""
from math import isqrt,gcd
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
def split(x):
    u=1
    for j in range(2,isqrt(x)+1):
        while x%(j*j)==0:
            u*=j;x//=j*j
    return x,u
def sq(x):return isqrt(x)**2==x
counts=Counter()
for v in (1,3):
    for d in range(1,1002,2):
        s,u=split(d);S,H=split(d*v)
        seen={}
        for e in range(1,1602,2):
            w=isqrt(e//s)
            adj=s*w*w==e
            assert adj==sq(e*d)
            M=d**4+16*v*d*(d+e)**2
            if not sq(M):continue
            counts['norm']+=1
            X=isqrt(M);Y=4*H*(d+e);g=gcd(X,Y)
            X//=g;Y//=g
            n=d**4//(g*g)
            assert X*X-S*Y*Y==n and gcd(n,Y)==1
            r=(X*pow(Y,-1,n))%n
            assert (r*r-S)%n==0
            if (g,r) in seen:
                x,y=seen[g,r]
                assert (x*X-S*y*Y)%n==0 and (x*Y-y*X)%n==0
                counts['same class']+=1
            seen[g,r]=X,Y
            if not adj:continue
            counts['both']+=1
            assert isqrt(M)%(s*s*u)==0
            z=isqrt(M)//(s*s*u)
            assert z>u**3 and s*(z*z-u**6)==16*v*(u*u+w*w)**2
            assert v*(u*u+w*w)%s==0
            assert (s*u)**3<=8*v*(d+e)**2
assert counts['both']>0
ratios=[F(13,24),F(3,4),F(9,16),F(4,7),F(11,20),F(5,6),F(21,40),F(15,28),F(17,32)]
assert min(ratios)==F(21,40)
print(counts,'minimum ratio',min(ratios))

# Force a long same-class family of primitive pairs (norm 7).
x,y=3,1
for j in range(30):
    X,Y=3*x+4*y,2*x+3*y
    assert X*X-2*Y*Y==7 and gcd(X,Y)==1
    assert (X*y-Y*x)%7==0
    assert ((X*x-2*Y*y)//7,(Y*x-X*y)//7)==(3,2)
    x,y=X,Y
print('synthetic unit spacings',j+1)
