# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Verify p^3 laws with actual valid starting fractions by CRT; include square cells."""
from collections import Counter
from fractions import Fraction as R
from math import gcd,isqrt
if not __debug__:raise RuntimeError
counts=Counter()
def val(Q,p):
    return Q.numerator*pow(Q.denominator,-1,p*p)%(p*p)
def root(S):
    return isqrt((S.denominator-1)//S.numerator)+1
for w,X,Y in [(1,1,1),(1,1,2),(1,2,1),(1,2,2),(2,1,3),(2,2,6),(3,2,1),(4,1,15)]:
    M=w**5
    a=next(j for j in range(M) if gcd(j,w)==1 and ((j**3-2*j*w*w)*X-(j*j-w*w)*Y)%M==0)
    delta=Y*Y+4*w*w*X*X
    for p in (7,11,19,23,31):
        if w*X*Y*delta%p==0:continue
        roots=[j for j in range(p) if (X*j*j-j*Y-w*w*X)%p==0]
        assert len(roots)==(2 if pow(delta,(p-1)//2,p)==1 else 0)
        squares={i*i%(p*p) for i in range(p*p) if i%p}
        for u in roots:
            stat=Counter()
            for k in range(p*p):
                t=a+M*((u+p*k-a)*pow(M,-1,p**3)%(p**3)+250*p**3)
                assert t%M==a and t%p**3==u+p*k
                n,r=divmod((t*t-w*w)*X-t*Y,w**4)
                m,s=divmod(t*n*w*w-(t*X-Y),w**3)
                assert not r and not s and n%p==0 and (m*t)%p,(w,X,Y,a,p,u,k,t,n,m,r,s)
                if n%(p*p)==0:continue
                S=R(t,w*n*m)
                assert S.denominator%p==0 and S.denominator%(p*p)
                assert root(S)==n
                S-=R(1,n*n)
                assert root(S)==m
                S-=R(1,m*m)
                z=val(-p*p*S,p)
                h=n//p
                assert z!=pow(h,-2,p*p)
                assert z==(pow(h,-1,p*p)-p*t*pow(2*w*m,-1,p*p))**2%(p*p)
                stat[z]+=1
                counts['lift']+=1
            assert set(stat)==squares and set(stat.values())=={2}
            counts['root']+=1
            counts['square cell']+=int(isqrt(delta)**2==delta)
assert counts['square cell']>0
print(counts)
