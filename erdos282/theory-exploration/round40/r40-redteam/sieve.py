# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite checks of diagonal sieve and true full-cell weights. No tests of infinite asymptotics."""
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm,log,isqrt,prod
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for B in (1,3,9,19):
    for q in (13,77,3*7*11,19*23):
        for R in (23,57,130,401):
            ps=[p for p in range(B+1,110) if p%4==3 and all(p%i for i in range(2,isqrt(p)+1)) and q%p]
            S={1:(1,1)}
            for p in ps:
                S.update({d*p:(-m,v*(p-1)) for d,(m,v) in list(S.items()) if d*p<=R})
            H=sum(F(1,v) for m,v in S.values())
            w={d:d*sum(F(m//S[d][0]*m,v) for r,(m,v) in S.items() if r%d==0)/H for d in S}
            assert w[1]==1 and all(abs(w[d])<=d for d in w)
            assert sum(w[d]*w[e]/lcm(d,e) for d,e in product(w,repeat=2))==1/H
            T=321
            sup=sum(sum(w[d] for d in S if n%d==0)**2 for n in range(T,2*T))
            sift=sum(all(n%p for p in ps) for n in range(T,2*T))
            assert sift<=sup<=T/H+sum(map(abs,w.values()))**2
            C['sieves']+=1
# Extend the permissive predecessor count by a linear entrance term.
N=120000;S=[0]*(N+1);p=4;peak=0
for n in range(5,N+1):
    while p+1<n and (2*p+1)*n*n>p*p*(p+1)**2:p+=1
    assert (2*p+1)*n*n<=p*p*(p+1)**2
    if p>=5:assert (2*p-1)*n*n>p*p*(p-1)**2
    c=8*n+S[p]
    S[n]=S[n-1]+c
    peak=max(peak,c*(log(n)+2)/n**2)
    C['prefixes by root']+=1
# The unrestricted sum over children need not be <= the parent's full width.
for j in range(6,1200):
    D=F(1,(j-1)**2)-F(1,j*j)
    n=isqrt(D.denominator//D.numerator)+1
    assert F(1,n*n)<D<=F(1,(n-1)**2)
    assert 8*n**2>j**3
    assert F(1,(n-1)**2)/D<=(F(n,n-1))**2
    C['overhangs']+=int(D<F(1,(n-1)**2))
print(C,'max normalized load',round(peak,5))
