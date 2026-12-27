# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Generate actual short words in both windows; separately test strict triples."""
from fractions import Fraction as F
from math import isqrt,gcd
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def word(z):
    A=[]
    while z:
        n=max(1+isqrt((z.denominator-1)//z.numerator),A[-1]+1 if A else 1)
        z-=F(1,n*n);A.append(n)
        assert len(A)<=10
    return A
def triple(n,m,N):
    z=F(1,n*n)+F(1,m*m)+F(1,N*N)
    if z*(n-1)**2>=1 or (z-F(1,n*n))*(m-1)**2>=1:return
    a,q=z.numerator,z.denominator
    g=gcd(N,n*m);r=N//g;s=n*m//g
    u=a*n*n-q
    assert F(N,n*m)==F(r,s)
    assert word(z)==[n,m,N] and word(1+z)==[1,n,m,N]
    assert r*r*u*m*m==(r*r*n*n+s*s)*q
    assert q%(r*r)==0
    X=2*a*r*r*n*n+a*s*s-u*r*r
    Y=4*a*u*r**4*m*m
    assert X*X-Y==(a*s*s+u*r*r)**2 and X>r*r*q
    assert N*N*(a*s)**2*u<=64*q**3*r*r
    if isqrt(a*u)**2==a*u:
        C['equal']+=1
        assert (a*s*s+u*r*r)**2>=X and q<=4*r*r*(a*s)**4*u*u
    assert u*u!=4*a*(u*m*m-q*n*n)
    C['r=1' if r==1 else 'r>1']+=1
    if N>q:C['N>q']+=1
for n in range(2,49):
    for m in {n+1,n**2,n**2-1,isqrt(n**3)+1,isqrt(n**3//2)+2}:
        for N in {n*m,n*m+1,m**2,2*n*m,m**2-1,m**2+1,isqrt(m**3)+1}:
            triple(n,m,N)
triple(41,2059,84419)
assert word(F(3,5041))==[41,2059,84419]
for q in range(2,401):
    for a in range(1,q//16+1):
        if gcd(a,q)!=1:continue
        z=F(a,q);L=[]
        for i in range(3):
            n=isqrt((z.denominator-1)//z.numerator)+1
            L.append(n);z-=F(1,n*n)
            if not z:break
        if not z and len(L)==3:triple(*L)
for t in range(3,10):
    z=sum(F(1,i*i) for i in range(2,t+2))
    assert word(z)==list(range(2,t+2))
    C['initial exceptions']+=1
print(C)
assert C['equal'] and C['N>q'] and C['r=1'] and C['r>1']
