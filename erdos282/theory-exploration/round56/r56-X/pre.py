# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test the forced predecessor on real ordinary triples. No claim of completeness outside w=1."""
from fractions import Fraction as F
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
def decomp(q):
    b=t=1;p=2
    while p*p<=q:
        if q%(p*p)==0:
            t*=p
            while q%(p*p)==0:
                b*=p;q//=p*p
        p+=1
    return b,q,t
C=Counter()
examples=[]
def test(n,m,N):
    x=F(1,n*n)+F(1,m*m)+F(1,N*N)
    if x*(n-1)**2>=1 or (x-F(1,n*n))*(m-1)**2>=1:return
    a,q=x.numerator,x.denominator
    b,c,t=decomp(q)
    assert q==b*b*c
    for h in range(2,min(n,14)):
        y=x+F(1,h*h)
        A,Q=y.numerator,y.denominator
        l,d,r=decomp(Q)
        assert (b*h)%l==0 and (l*h)%b==0 and (l*b)%h==0
        pred=h==b and gcd(b,c)==1 and (a+c)%(b*b//t)==0
        assert pred==(l==1),(n,m,N,a,q,b,c,t,h,A,Q,l,d,r,pred)
        C['tested']+=1
        if pred:
            C['arith']+=1
            if y*(h-1)**2<1:
                C['greedy']+=1
                if len(examples)<8:examples.append((A,Q,h,n,m,N))
for n,m,N in ((5,13,65),(10,26,130),(13,34,442),(58,338,4901)):test(n,m,N)
for n in range(5,17):
    for m in range(n+1,55):
        for N in range(m+1,260,7):test(n,m,N)
print(C,examples)
