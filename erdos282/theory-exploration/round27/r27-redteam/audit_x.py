# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Obtain roots by reduced rational subtraction, check local identities."""
from math import gcd,isqrt,lcm
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def root(R):
    n=isqrt(R.denominator//R.numerator)
    return n+1 if R*n*n!=1 else n
def square(t):
    return t>=0 and isqrt(t.numerator)**2==t.numerator and isqrt(t.denominator)**2==t.denominator
def check(n,h,N=None,g=None):
    R=1/(n*n-h*h)
    if root(R)!=n:return
    S=R-F(1,n*n)
    m=root(S)
    T=S-F(1,m*m)
    if not T:return
    H2=m*m-1/S
    c=2*m-2*n*n/h+h
    assert H2==n*n*c/h+(h-c)**2/4
    b=R.denominator
    d=gcd(b,n*n);k=lcm(b,n*n)//S.denominator
    e,rem=divmod(d,k)
    assert not rem and h*h*R.numerator*e==d*d*S.numerator
    if c==0:
        t=(n/h).denominator
        assert h%2==0 and d==(h/t)**2 and k==t*t and e==h*h/t**4
        assert (2*h*isqrt(T.numerator))%t**4==0 and T.numerator==isqrt(T.numerator)**2
        C['D']+=1;C['D t>1']+=t>1
    elif c>0:
        C['positive']+=1
        if square(H2*h/c):C['matched']+=1
        else:C['mismatch']+=1
        r=c/h
        r0=r.numerator*r.denominator
        # Outside a,a',num(c),den(c) the odd part of v_p(r) costs p^2 in e.
        A=R.numerator*S.numerator*c.numerator*c.denominator
        while (v:=gcd(r0,A))>1:r0//=v
        p=2
        while p*p<=r0:
            if r0%p==0:
                power=0
                while r0%p==0:r0//=p;power+=1
                assert power%2==0 or e%(p*p)==0
            p+=1
        assert e%(r0*r0)==0
    else:C['negative finite']+=1
    if N is None:return
    P=R+F(1,N*N)
    if root(P)!=N:return
    assert N*N-1/P==g*g
    a=2*n-2*N*N/g+g
    assert h*h==a*n+(g*g-a*a)/4
    C['triple']+=1;C['nonunit triple']+=P.numerator>1
    if c>0:
        assert H2-(c/h)*(n+a*h/(8*c))**2==(g*g-a*a)/16-h*c/2+c*c/4-a*a*h/(64*c)
        C['triple expansion']+=1
for n in range(4,175):
    for q in (1,2,3):
        for p in range(1,1+isqrt((2*n-2)*q*q)):
            if gcd(p,q)==1:check(n,F(p,q))
for N in range(12,105):
    for n in (N*N,N*N//2,N*N//3):
        for t in range(N,4*N, max(1,N//5)):
            h=abs(F((t*t-1)*N-2*t*n,t*t+1))
            l=F((t*t-1)*n+2*t*N,t*t+1)
            if h:check(n,h,N,N*N/l)
for h in range(2,100,2):
    for n in range(h*h, h*h+4*h,h//2):
        check(n,F(h))
assert all(C[t] for t in ('D','D t>1','matched','mismatch','nonunit triple','triple expansion'))
print('PASS',sorted(C.items()))
