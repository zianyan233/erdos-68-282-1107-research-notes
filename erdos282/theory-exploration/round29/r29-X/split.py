# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact sign split and tied cancellation over generated two-edge returns."""
from fractions import Fraction as F
from collections import Counter
from math import gcd,isqrt,lcm
if not __debug__:raise RuntimeError()
def step(R,n):
    S=R-F(1,n*n)
    d=gcd(R.denominator,n*n)
    k=lcm(R.denominator,n*n)//S.denominator
    assert d%k==0
    return S,d,k,d//k
def check(R,n,m):
    S,d,k,e=step(R,n)
    W,f,l,z=step(S,m)
    a,b=R.numerator,R.denominator
    D2=n*n*m*m*W/R
    D=F(isqrt(D2.numerator),isqrt(D2.denominator))
    assert D>0 and D*D==D2
    g=gcd(n,m);N=n//g;M=m//g;P=N*N+M*M
    E=g*g//gcd(g*g,b)
    J=gcd(E,P)
    assert f%E==0 and l%J==0 and d*f%(g*g)==0
    Z=D/(g*g);T=Z.denominator
    assert (a*e*z)%(T*T)==0
    A=T*N*M+Z.numerator;B=T*N*M-Z.numerator
    assert A>B>0 and A*B*a*g*g==T*T*P*b
    assert gcd(gcd(A,B),P)<=2
    V=P//gcd(P,a*E)
    V//=gcd(V,2)
    L=gcd(A,V);U=gcd(B,V)
    assert V==L*U and gcd(L,U)==1
    assert 4*a*J*T*N*min(L,U)>M
    assert 4*a*J*T*N*M*min(L,U)>P
    return (L>1 and U>1,J>1,T>1)
if __name__=='__main__':
    out=Counter()
    for n in range(5,90):
        for m in range(isqrt(n**3//2)+1,2*n*n,3*n//2):
            for D in (F(1),F(n,3),F(n),F(isqrt(n**4//m),5)):
                h2=(D*D+n**4)/(m*m+n*n)
                if h2<2*n-1 and D*D<(2*m-1)*h2:
                    out[check(1/(n*n-h2),n,m)]+=1
    print('PASS sign split samples ((both nontrivial,tied,twist),count)',sorted(out.items()))
