# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check exact norms by reduced fractions, and generate triangles independently."""
from fractions import Fraction as F
from math import isqrt,gcd
from collections import Counter
if not __debug__:raise RuntimeError()
def sq(t):return isqrt(t.numerator)**2==t.numerator and isqrt(t.denominator)**2==t.denominator
def step(x):
    n=isqrt(x.denominator//x.numerator)
    if x*n*n==1:return n,0
    return n+1,x-F(1,(n+1)**2)
C=Counter()
for a in range(1,5):
    for b in range(10,42000):
        if gcd(a,b)!=1:continue
        R=F(a,b)
        n,S=step(R)
        if not S:continue
        m,W=step(S)
        if not W:continue
        u=n*n*a-b
        assert S.numerator*n**4%u==0
        P=n*n+m*m
        Y=isqrt(P)
        for y in (Y,Y+1):
            s=y*y-P
            if abs(s)>n//3:continue
            k=y-m;d=4*k*k-F(u,a)
            if s==0:
                C['square']+=1
                if a==1:assert not sq(W/R)
                if d>0:
                    assert d*y*y==4*k**3*y-k**4-F(u,a)*(m*m-1/S)
            if d==0:
                assert F(2*m)-F(n*n,k)+2*k==k+F(s,k)<2
            if sq(W/R):
                C['return']+=1
                assert d!=1 or a!=1
                if s>0 and a==1:
                    j=n-2*k*k
                    assert d==2 and 0<=j<s and s*s+s>=k
for k in range(1,62):
    for n in range(2*k*k-1,4*k*k+1):
        if (n*n-k*k)%(2*k):continue
        m=(n*n-k*k)//(2*k)
        if m<=0:continue
        # 1/S between (m-1)^2 and m^2; invert for the feasible h^2.
        lo=F(n**4,n*n+m*m)
        hi=F(n**4,n*n+(m-1)**2)
        for h2 in range(int(lo)+1,min(2*n-1,int(hi)+1)):
            if h2>=hi:continue
            R=F(1,n*n-h2)
            N,S=step(R);M,W=step(S)
            assert (N,M)==(n,m) and W>0 and not sq(W/R)
            C['triangle']+=1
print('PASS',sorted(C.items()))
