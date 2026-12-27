# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Reverse enumeration and independent exact arithmetic for the square packet."""
from fractions import Fraction as F
from math import isqrt,gcd
if not __debug__:raise RuntimeError('assertions required')

def divisors_squared(x):
    d=2;w=[1]
    while x>1:
        if d*d>x:d=x
        e=0
        while x%d==0:x//=d;e+=1
        if e:w=[v*d**j for v in w for j in range(2*e+1)]
        d+=1
    return w

checked=relaxed=over=large=0
for h in range(3,10000,4):
    A=(h-1)//2;C=A*(A+1)
    for H in divisors_squared(C):
        if H%2 or H<=A+1:continue
        checked+=1
        if H>2*C:over+=1
        n2=h*(H*H-A*A)
        n=isqrt(n2)
        if n*n!=n2:continue
        relaxed+=1
        if H>2*C:large+=1
        m=H*H-C
        assert n*n//h-A==m and m*m%H==0
        t=H//gcd(H,m);ell=C*t//H
        assert ell*H==C*t and gcd(t,ell)==1
        y=m*m//H-H//2
        # Actual denominator in the reciprocal after the state (y,H/2).
        inv=F(y*y*(y*y-(H//2)**2),(H//2)**2)
        Z=isqrt(inv.denominator)
        assert Z*Z==inv.denominator and (2*H*Z)%t**4==0 and (2*C*Z)%t**3==0
        assert ell**4*H**3<=2*C**4*Z
        for a,b in [(1,1),(5,3),(2,7)]:
            L=1024*b**4
            K=L*h*ell**2-a**4*t*t
            assert Z*(K*K-L*L*ell**4)%(t*t)==0
            if abs(K)==L*ell*ell:assert (2*Z*a**4*L)%t==0
print('reverse H divisors, relaxed squares, H>2C, squares there',checked,relaxed,over,large)
assert relaxed and not large

# Test algebra of the incoming edge separately, even without an outgoing DOD.
count=neg=0
for B in range(1,18):
    for u in range(1,31):
        if gcd(B,u)>1:continue
        g=F(u,B)
        for N in range(u,300,u):
            X=N*N-g*g
            if X<=(N-1)**2:continue
            V=N*N*X/(g*g)
            assert V.denominator==1
            r=isqrt(V.numerator)+1
            if V==(r-1)**2:continue
            c=2*r-2*N*N/g+g
            assert (B*c).denominator==1
            assert r*r-V==c*r+(g*g-c*c)/4
            if c<0:
                neg+=1
                assert r-1<B**3
            count+=1
# The sign cannot be assumed: u=N^2, B=(N^2+1)/10.
for N in range(103,404,10):
    B=(N*N+1)//10
    g=F(N*N,B);r=B-5
    assert N*N-g*g>(N-1)**2
    assert r*r-(B*B-N*N)==24<2*r-1
    assert 2*r-2*N*N/g+g==-F(1,B)
    assert r-1<B**3
    count+=1;neg+=1
print('incoming reciprocal identities, negative corrections',count,neg)
