# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Construct common local late roots and test the exact scaled sum in rational arithmetic."""
from math import gcd,prod
from random import Random
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
rng=Random(4101)
def crt(pairs):
    z=0;l=1
    for a,b in pairs:
        z+=l*((a-z)*pow(l,-1,b)%b)
        l*=b
    return z,l
C=Counter()
pool=[3,7,11,19,23,31,43,47,59,67,71,79,83,103]
for trial in range(180):
    ps=rng.sample(pool,rng.randrange(2,len(pool)+1))
    M=prod(ps);cu=[];cv=[];early=[]
    for p in ps:
        a=rng.randrange(1,p*p)
        while gcd(a,M)!=1:a=rng.randrange(1,p*p)
        early.append(a*p)
        target=-pow(a,-2,p*p)
        sq={i*i%p:i for i in range(1,p)}
        pairs=[(x,sq[(target-x*x)%p]) for x in range(1,p) if (target-x*x)%p in sq]
        assert len(pairs)==(p+1)//2
        x,y=rng.choice(pairs)
        x+=p*((target-x*x-y*y)//p*pow(2*x,-1,p)%p)
        assert (x*x+y*y-target)%(p*p)==0
        cu.append((pow(x*(M//p),-1,p*p),p*p))
        cv.append((pow(y*(M//p),-1,p*p),p*p))
    a,l=crt(cu);b,ll=crt(cv)
    assert l==ll==M*M
    U=M*(a+l);V=M*(b+l*U**2)
    assert V>U**2 and all(U%(p*p)!=0 and V%(p*p)!=0 for p in ps)
    S=F(1,U*U)+F(1,V*V)
    Z=S+sum(F(1,n*n) for n in early)
    assert gcd(Z.denominator,M)==1
    for p,n in zip(ps,early):
        R=-p*p*S
        assert R.numerator*pow(R.denominator,-1,p*p)%(p*p)==pow(n//p,-2,p*p)
        C['decoded primes']+=1
    C['joint pairs']+=1
for p in pool:
    s={pow(a,-2,p*p) for a in range(1,p*p) if a%p}
    for t in (1,2,p-1):
        sq={a*a%p for a in range(1,p)}
        allowed=[a for a in s if (-a-pow(t,-2,p))%p in sq]
        assert F(len(allowed),len(s))==F(p+1,2*(p-1))
        C['half tests']+=1
print(C)
