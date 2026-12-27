# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact subtraction and interval checks. Separate small numerical test of frequency regrouping."""
from fractions import Fraction as F
from math import gcd,lcm,isqrt,pi,sqrt,cos,sin
from collections import Counter,defaultdict
if not __debug__:raise RuntimeError()
C=Counter()
def step(r):
    n=isqrt(int(1/r))
    if r*n*n!=1:n+=1
    return n,r-F(1,n*n)
for n in range(10,230):
    for a in range(1,7):
        for B in range(1,18):
            if gcd(a,B)!=1 or isqrt(a*B)**2==a*B:continue
            b=a*n*n-B
            N,S=step(F(a,b));m,W=step(S)
            assert N==n and W>=0
            L=S.numerator*m*m-S.denominator
            u,v=gcd(n,m),gcd(b,m)
            d=lcm(u,v)
            assert L<=W.numerator*(d*B)**4
            if L:
                g=gcd(L,m**4)
                assert (S.denominator**2)%g==0 and (u*v)**4%g==0
            else:C['zero']+=1
            for f in {u,v,d}:
                # Enumerate all coprime partitions.
                assert any(f%k==0 and gcd(k,f//k)==1 and n%k==b%(f//k)==0
                           for k in range(1,f+1))
            # distance of m from each irrational centre bounded by 1+h
            for x2 in (F(a*n**4,B),F(b*b,a*B)):
                bound=1+isqrt(B//a)+1
                assert max(m-bound,0)**2<=x2<=(m+bound)**2
            C['strict first']+=1
            if n>80 and W.numerator<=n:C['low second']+=1
assert C['zero']
def ex(x):return complex(cos(2*pi*x),sin(2*pi*x))
for D,K,X in [(2,7,91),(6,4,123),(16,11,180)]:
    alpha=sqrt(3/2)
    sums=0;upper=0;weight=Counter();diagonal=0
    for f in range(D,2*D):
        seq=[n for n in range(X,2*X) if n%f==1]
        for j in range(1,K):
            sums+=abs(sum(ex(j*alpha*n*n/f) for n in seq))**2
            diagonal+=len(seq)
            for r in range(1,len(seq)):
                z=j*f*r
                weight[z]+=1
                x=2*alpha*z
                upper+=min(X/D+1,1/abs(x-round(x)))
    grouped=sum(w*min(X/D+1,1/abs(2*alpha*z-round(2*alpha*z))) for z,w in weight.items())
    assert max(weight)<=K*X and abs(upper-grouped)<1e-7 and sums<=diagonal+2*grouped
    C['frequency regrouping']+=1
print('PASS',C)
