# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Construct actual greedy terminating shadows of a fixed ordinary pair.
Test valuations, precision, cofactor support, rational separation."""
from math import isqrt,gcd
from fractions import Fraction as F
if not __debug__:raise RuntimeError
def mod(v,m):return v.numerator*pow(v.denominator,-1,m)%m
def crt(a,b):
    r,M=0,1
    for x,m in zip(a,b):
        r+=((x-r)*pow(M,-1,m)%m)*M;M*=m
    return r,M
def root(seed,modulus,avoid,minimum):
    z=seed+modulus*(1+minimum//modulus)
    while gcd(z,avoid)>1:z+=modulus
    return z
def test(t,l):
    n=t*t-t-1;m=t*n-t+1
    S=F(t,n*m);q=S.denominator;P=F(1,n*n)+F(1,m*m);U=S-P
    D=11*19
    assert gcd(n//D,D)==1 and n%D==0
    a=[];b=[];mods=[]
    for p in (11,19):
        M=p**(l+2)
        # fix first root cofactor and lift the other cofactor directly
        c=mod(p*p*U,M)
        f=lambda i:pow(D//p*i,-2,M)
        i,j=next((i,j) for i in range(1,p) for j in range(1,p) if (f(i)+f(j)-c)%p==0)
        z=p
        while z<M:
            j=next(j+k*z for k in range(p) if (f(i)+f(j+k*z)-c)%(z*p)==0)
            z*=p
        a.append(i);b.append(j);mods.append(M)
    r=root(*crt(a,mods),n*m,2*isqrt(U.denominator//U.numerator)+10)
    x=D*r;y=D*root(*crt(b,mods),n*m*r,x*x)
    T=P+F(1,x*x)+F(1,y*y)
    assert P<T<S and gcd(x,y)==D
    assert gcd(x*y//D**2,n*m*q)==1
    assert (S-T).numerator%D**l==0 and gcd((S-T).denominator,D)==1
    assert T.denominator*q*U>D**(l+2)
    assert (n*m*T).denominator*n*m*U>D**(l+1)
    for z in (n,m,x,y):
        assert isqrt((T.denominator-1)//T.numerator)+1==z
        T-=F(1,z*z)
    assert not T
for l in (0,1,3,8):
    L=[]
    for t in range(200,2000):
        n=t*t-t-1
        if n%209 or gcd(n//209,209)>1:continue
        test(t,l);L.append(t)
    assert L
    print('precision',l,'exact rational examples',len(L))
