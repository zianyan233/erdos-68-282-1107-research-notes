# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact arithmetic for the small/medium/large split and extremal powers."""
from math import isqrt,gcd,lcm
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
def exps(e,t):
    k=(t-F(9,2)*e)/5
    l=F(3,5)*(1+e)
    # fixed a,B, after allowing sqrt(B) at each relevant step
    assert 2-t+4*(k+e)+e/2==2-k
    assert 2*k<l and k>0
    assert (1+l+e)/2<=1-k
    assert 2+2*e-2*l<=1-k
    assert 1-k+e/2+2*e==1-t/5+17*e/5
for e,t in [(F(0),F(1,100)),(F(0),F(1)),(F(1,20),F(1)),(F(1,20),F(17,20))]:exps(e,t)
C=Counter()
for n in range(50,510):
    for a in range(1,8):
        for B in range(1,28):
            if gcd(a,B)!=1 or isqrt(a*B)**2==a*B:continue
            b=a*n*n-B
            den=b*n*n
            m=isqrt(den//B)
            m+=m*m*B!=den
            g=gcd(B,den);L=(m*m*B-den)//g
            w=L//gcd(L,m**4)
            u,v=gcd(n,m),gcd(b,m)
            d=lcm(u,v)
            assert d<=m and d==u*v//gcd(u,v)
            assert gcd(u,v)==gcd(d,B,n) and B%gcd(u,v)==0
            assert L<=w*(u*v)**4
            # coprime split into zero and quadratic progressions
            # a prime of d may split via either u or v; assign its full power.
            left=1;right=d
            while (f:=gcd(right,d//u))>1:
                left*=f;right//=f
            assert b%left==0 and n%right==0 and gcd(left,right)==1
            j=n*n//u
            assert not j%n
            j=b//v
            assert (a*n*n-B)%j==0
            C['pairs']+=1
            C['overlap']+=int(gcd(u,v)>1)
            C['zero']+=int(L==0)
            C['small numerator']+=int(w<=n)
print('PASS',C)
