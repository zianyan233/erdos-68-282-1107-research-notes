# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Recover both finite-place inputs by direct reduced fraction arithmetic."""
from fractions import Fraction as F
from math import isqrt,gcd,lcm
if not __debug__:raise RuntimeError("assertions required")
def root(r):return 1+isqrt((r.denominator-1)//r.numerator)
def raw(r,n):
    b=r.denominator
    d=gcd(n*n,b)
    H=(n*n*r.numerator-b)//d
    k=gcd(n*n,H)
    nxt=r-F(1,n*n)
    assert nxt>0
    assert nxt.numerator==H//k and nxt.denominator==lcm(b,n*n)//k
    # Algebraic trace computed from the ratio x^2/n^2.
    t=2*(n*n*r+1)/(n*n*r-1)
    assert t.denominator==H//gcd(4,H)
    return t,b//d,d,H,k
count=0;zero=None;lost=None
for b in range(64,4100):
    for a in range(1,b//49+1):
        if gcd(a,b)>1:continue
        r=F(a,b);n=root(r)
        s=r-F(1,n*n)
        if s<=0:continue
        m=root(s)
        if s==F(1,m*m):continue
        t,D,d,H,k=raw(r,n)
        v,E,_,J,_=raw(s,m)
        common=gcd((t*t-4).numerator,(v-2).numerator)
        assert common%gcd(D*n*n//d,E)==0
        assert E<=common*d
        assert gcd(J,s.numerator)==1
        if common==1 and zero is None:zero=(a,b,n,m)
        if k==H and t.denominator>1 and lost is None:lost=(a,b,n,H,k)
        count+=1
assert count>90000 and zero and lost
print("PASS: reduced positive two-step samples",count,"zero common order",zero,"pole fully canceled before next numerator",lost)
# Check four branches using rational formal w=base^k; tests identities,
# not the existence of a strict quadratic-unit orbit for these parameters.
for i in range(2,60):
    for k,l in [(1,2),(1,1),(2,3),(3,4)]:
        q=F(i);w=q**k;v=q**l;h=F(7,2)
        hp=h*(w*w-w**-2)/(2*(v-1/v))
        m=hp*(v+1/v)/2
        c=2*m-h*(w*w+w**-2)/2
        if l==2:assert c==0 and hp==h/2
        if l==1:assert c==h and hp==h*(w+1/w)/2
        if l==3:
            z=w+1/w
            assert c==h/(z+1) and hp==c*(q+1/q)*z/2
        if l==4:
            z=q*q+q**-2
            assert c==h/z and hp==c*(z*z-1)/2
for a in range(3,26):
    f=[0,1]
    for _ in range(100):f.append(a*f[-1]-f[-2])
    for k in range(1,50):
        for l in range(1,100):assert gcd(f[2*k],f[l])==f[gcd(2*k,l)]
print("PASS: 232 exact ratio identities; 111573 Lucas gcd checks")
