# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd,isqrt,lcm
from fractions import Fraction as F
from collections import Counter,defaultdict
if not __debug__:raise RuntimeError()
def decomp(x):
    t=x;p=2;f=v=w=1
    while p*p<=t:
        e=0
        while t%p==0:e+=1;t//=p
        f*=p**(e%2);v*=p**(e//2);w*=p**((e+3)//4)
        p+=1
    assert f*t*v*v==x
    return f*t,v,w*t
def direct(R):
    x=isqrt(int(1/R))
    if R*x*x==1:return x,0
    return x+1,R-F(1,(x+1)**2)
C=Counter();G=defaultdict(set)
def test(a,b):
    R=F(a,b);a=R.numerator
    n,S=direct(R)
    if not S:return
    m,W=direct(S)
    if not W:return
    P=n*n+m*m
    for Y in (isqrt(P),isqrt(P)+1):
        s=Y*Y-P
        if abs(s)>n//2:continue
        c=S.numerator
        k=Y-m
        B=a*n*n-R.denominator
        l=4*a*k*k-B
        if not l or not k or c>20:continue
        assert B==c*gcd(B,n**4)
        f,v,_=decomp(B)
        w=decomp(B//c)[2]
        assert n%lcm(f//gcd(f,c),w)==0
        assert gcd(k,B)==gcd(k,l)
        if s==0:
            C['exact']+=1
            u=decomp(k)[1]
            assert n%lcm(k//u,w)==0 and n*u*v*v*c*abs(l)>=k*B
            if l<0:
                assert k==1
                C["negative"]+=1
        C['band']+=1
        if l>0:
            L=4*a*l;z=4*a*k;D=4*a*f
            assert z*z-D*v*v==L
            G[L,D,z%L,v%L].add((z,v))
    return n,m,S
for a in range(1,7):
    for b in range(11,48000):test(a,b)
n,m,S=test(5,5*5719**2-(4*5*49**2-7))
assert (n,m,S.numerator)==(5719,333720,1)
# Supplement sparse samples by z^2-8v^2=4, generated via 3+sqrt(8).
z,v=2,0
for _ in range(20):
    z,v=3*z+8*v,z+3*v
    assert z*z-8*v*v==4
    G[4,8,z%4,v%4].add((z,v))
for (L,D,_,_),g in G.items():
    a=sorted(g)
    for (x,y),(z,v) in zip(a,a[1:]):
        assert (z*x-D*v*y)%L==0 and (v*x-z*y)%L==0
        assert z*x-D*v*y>=2*L and v*x-z*y>=L
        C['unit ratio']+=1
assert C['unit ratio']>=16
print('PASS',C,'witness',n,m,S)
