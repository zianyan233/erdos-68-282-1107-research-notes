# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check raw growth inequality and actual exits at D, all comparisons integral."""
from fractions import Fraction as F
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def root(r):
    return 1+isqrt((r.denominator-1)//r.numerator)
def test(r):
    a,q=r.numerator,r.denominator
    n=root(r);assert n>=5
    u=a*n*n-q
    if not u:return
    s=r-F(1,n*n);m=root(s)
    z=s-F(1,m*m)
    if not z:return
    delta=u*m*m-q*n*n
    assert u*m*m==a*n**4-u*n*n+delta
    g=gcd(delta,q*n*n*m*m)
    assert z.numerator==delta//g and z.denominator==q*n*n*m*m//g
    if g>1:C['cancellation']+=1
    if u*u==4*a*delta:
        h=isqrt(u)
        assert a==1 and h*h==u and not h%2 and 2*h*m==2*n*n-h*h
        assert m*m-1/s==(h//2)**2
        C['D']+=1
    else:
        C['smooth']+=1
        if isqrt(a*u)**2==a*u:
            assert abs(u*u-4*a*delta)>q
            assert 5*a**4*u*u*delta>=q
            C['class gain']+=1
            k=root(z)
            nxt=z-F(1,k*k)
            if nxt:
                assert nxt.denominator<=5*4*64**2*q**7
                C['block']+=1
    for i in range(2,5):
        k=root(z)
        assert k**(8//2**(i-1))*(a*a*u)**2*delta<=(8*q)**8
        if i==2:assert k*k*a*a*u*delta<=(4*q)**4
        C['growth']+=1
        z-=F(1,k*k)
        if not z:
            C['terminal']+=1;break
for q in range(17,501):
    for a in range(1,(q-1)//16+1):
        if gcd(a,q)==1:test(F(a,q))
for j in range(1,8):
    h=2**j
    n=h*h+h
    for _ in range(j):
        r=F(1,n*n-h*h)
        assert root(r)==n
        m=root(r-F(1,n*n))
        assert m*h==n*n-h*h//2
        n=m;h//=2
    assert h==1 and root(F(1,n*n-1)-F(1,n*n))==n*n
    C['runs']+=1
for H in range(1,48):
    for n in range(H*H+5,H*H+200):
        r=F(1,n*n-H*H)
        s=r-F(1,n*n)
        m=root(s)
        if (2*n*n-H*H)%(2*H)==0:continue
        assert s>F(1,m*m)
        assert 2*(H*H*m*m-(n*n-H*H)*n*n)>=n*n-H*H
        C['exits']+=1
for b in range(2,16):
    for n in range(b*b+1,b*b+30):
        test(F(1,n*n-b*b))
test(F(3,5041))
assert C['class gain'] and C['block']
print(C)
