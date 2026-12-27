# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Scan actual reduced starting values, without prescribing D; audit every prime power."""
from fractions import Fraction as F
from math import gcd,isqrt,lcm
from collections import Counter
if not __debug__:raise RuntimeError()
def powers(x):
    p=2
    while p*p<=x:
        if x%p==0:
            t=1
            while x%p==0:x//=p;t*=p
            yield p,t
        p+=1
    if x>1:yield x,x
C=Counter()
for b in range(3,25000):
    for a in (1,2,3,5):
        if gcd(a,b)>1:continue
        R=F(a,b)
        n=isqrt(b//a)+1
        if (n-1)**2*R==1:continue
        S=R-F(1,n*n);m=isqrt(S.denominator//S.numerator)+1
        if (m-1)**2*S==1:continue
        W=S-F(1,m*m)
        r=W/R
        u,w=isqrt(r.numerator),isqrt(r.denominator)
        if u*u!=r.numerator or w*w!=r.denominator:continue
        C['returns']+=1
        g=gcd(m,n);P=(m*m+n*n)//(g*g)
        e=[]
        for x,y,t in ((R,S,n),(S,W,m)):
            # uncancelled numerator has divisor d*k; recover loss without lcm
            B=x.denominator;d=gcd(B,t*t)
            k=(x.numerator*t*t-B)//(d*y.numerator)
            assert k>0 and d%k==0
            e.append(d//k)
        E=g*g//gcd(g*g,b)
        J=gcd(E,P)
        T=F(n*m*u,g*g*w).denominator
        assert k%J==0 and a*e[0]*e[1]%(T*T)==0 and a*g*g%(T*T)==0
        assert g*g%(J)==0
        C['tied']+=J>1
        C['prime']+=len(list(powers(P)))==1 and next(powers(P))[0]==P
        for p,Q in powers(P):
            C['powers']+=1
            assert (p%4==1 or Q==2)
            if p==2:continue
            j=gcd(Q,J)
            assert Q*g*g<2*a*j*T*n*m
            B=P//Q
            assert m*m<4*a**3*n*n*B*B*g*g*J*J
            if p>k:
                assert j==1
                assert m*m<4*a**3*n*n*B*B*e[0]*e[1]
                C['untied tests']+=1
            if j>1:
                assert (n*n+m*m)%(j*g*g)==0 and g%p==0 and m%p==0
                C['tied tests']+=1
assert min(C.values())>0
print('PASS',sorted(C.items()))
