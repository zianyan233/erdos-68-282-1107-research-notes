# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite checks by reduced fractions; exact polynomial arithmetic with coefficient lists."""
from fractions import Fraction as F
from math import isqrt,gcd
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def root(R):
    n=isqrt(int(1/R))+1
    assert (n-1)**2<1/R<n*n
    return n
def nxt(R):return R-F(1,root(R)**2)
for J in range(2,9):
    for N in range(2**J,2**J+12*2**(J-1),2**(J-1)):
        for V in range(1,6):
            R=F(V*V,N*N*V*V-1)
            assert root(R)==N and R.numerator==V*V
            S=nxt(R)
            assert root(S)==V*N*N
            for i in range(1,J+1):
                assert S.numerator==1
                assert root(S)**2-1/S==(N//2**(i-1))**2
                S=nxt(S)
            C['tower']+=1
for a in range(1,10):
    for b in range(13,25000):
        R=F(a,b);n=isqrt(b//a)+1
        if R*(n-1)**2==1:continue
        g2=n*n-1/R;g=F(isqrt(g2.numerator),isqrt(g2.denominator))
        if g*g!=g2:continue
        S=nxt(R);m=root(S);c=2*m-2*n*n/g+g
        T=isqrt(S.numerator)
        assert T*T==S.numerator and g.numerator%T==0
        assert c.denominator==g.denominator*T//gcd(T,2)
        if c==0 or c==g:continue
        L=T*T*m*m-S.denominator
        E=(4*T*T*c).denominator;B=E*T*T*(g2-c*c)
        assert B.denominator==1 and nxt(S).numerator*B**4%L==0
        assert F(4*E*L-B,4*E*T*T*c)==m
        C['inverse']+=1
def mul(f,g):
    z=[F(0)]*(len(f)+len(g)-1)
    for j,x in enumerate(f):
        for k,y in enumerate(g):z[j+k]+=x*y
    return z
def sub(f,x):
    a=[f[-1]]
    for y in f[-2:0:-1]:a.append(a[-1]*x+y)
    return f[0]+a[-1]*x,a[::-1]
for s in range(3):
    for h in (F(1),F(1,2),F(4,3),F(2,3),F(3,2)):
        for c in (F(1),F(1,2),F(2,3),F(3,2),F(5,3)):
            f=[F(0),2**s/h]
            for _ in range(s):
                f=[2*z for z in mul(f,f)];f[0]-=1
            P=[F(0)]+[4*c*z for z in mul(f,f)]
            P[0]+=c*c;P[1]-=2*c;P[2]+=1
            assert len(P)==2**(s+1)+2
            for x in (c,-c):
                while len(P)>1:
                    u,Q=sub(P,x)
                    if u:break
                    P=Q;C['factor']+=1
            assert len(P)>1
            C['remaining']+=1
assert C['factor']>0
print('PASS',C)
