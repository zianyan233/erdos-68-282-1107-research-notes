# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Forcing moduli, and checks with actual reduced odd greedy subtractions."""
from math import gcd,isqrt,prod,log
from fractions import Fraction as F
if not __debug__:raise RuntimeError()
def prime_data(A,v,L):
    T={}
    for j in range(L+1):
        z=A+v*j
        q=2
        while q*q<=z:
            if z%q==0:
                e=0
                while not z%q:e+=1;z//=q
                T.setdefault(q,[]).append((j,e))
            q+=1
        if z>1:T.setdefault(z,[]).append((j,1))
    return T
def modulus(A,v,L):
    assert A>v>0 and v%2 and gcd(A,v)==1
    T=prime_data(A,v,L)
    return prod(p**(1 if p>2 and rows==[(rows[0][0],1)] else
                     2*max(e for _,e in rows)) for p,rows in T.items())
def direct(A,b,v,L):
    R=F(A,b)
    prev=1
    for i in range(L):
        q=R.denominator//R.numerator
        n=q+1 if q%2==0 else q+2
        assert n>prev and n%2 and (n-2)*R<1<n*R
        S=R-F(1,n)
        assert S.numerator==A+(i+1)*v and S.denominator==n*R.denominator
        prev=n;R=S
    return R.denominator.bit_length()
C=0;peak=0
for v in (1,3,5,9):
    for A in range(v+1,v+10):
        if gcd(A,v)>1:continue
        for L in (3,6,9,11):
            q=modulus(A,v,L)
            for t in (1,2,5):
                b=t*q-v
                if b<=4*A:continue
                peak=max(peak,direct(A,b,v,L));C+=1
print('PASS actual greedy inputs, peak bits',C,peak)
for A,v in ((2,1),(8,3),(8,5)):
    L=5000;T=prime_data(A,v,L)
    lo=prod(p**min(2,len(R)) for p,R in T.items() if p>2 and (A-v)%p)
    hi=modulus(A,v,L)
    assert hi%lo==0
    print('log lower/upper per step at L=5000',A,v,round(log(lo)/L,5),round(log(hi)/L,5))
