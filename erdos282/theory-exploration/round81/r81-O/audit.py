# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Validate the local over-approximations against original rational steps.
Independent critical-center checks with rational arithmetic on the final three.
"""
from math import gcd
from fractions import Fraction
from random import Random
from certificate import (allowed,transport,height,active,run,refine_more,pairs,remain)
from collections import Counter

def vp(z,p):
    assert z>0
    return 0 if z%p else 1+vp(z//p,p)

def ordinary_rows():
    rng=Random(81282)
    c=Counter()
    for i in range(30000):
        x=rng.randrange(2,401)
        b=2*rng.randrange(2*x,10**8)+1
        if gcd(x,b)!=1:continue
        n=(b+x-1)//x
        if n%2==0:n+=1
        F=Fraction(x,b)-Fraction(1,n)
        y,z=F.numerator,F.denominator
        if not 2<=y<=400:continue
        g=b*n//z
        e=x,y,g;r=x*n-b
        assert y*g==r
        p=rng.choice((2,3,5,7,11,13,17,19,23,53,67,89,163,229))
        base=2 if p==2 else p
        if p!=2:
            while base*p<400:base*=p
            if b%base==0 or z%base==0:continue
        assert p==2 or base==height(p,400)
        L=(8,64) if p==2 else {p,base}
        if i%500==0:allowed.cache_clear()
        for m in L:
            A=allowed(e,p,m,height(p,400))
            assert z%m in A[b%m]
            if p!=2 and vp(2*b+r,p)>vp(b,p):
                assert active((e,b%m),0,p)
            c["fixed"]+=1
        Q=p**vp(x*g,p)
        data=r,Q,x*g//Q,vp(g,p),vp(r,p)
        for M in (base,p*base):
            assert any(z%K==w for K,w in transport(e,M,b%M,p,base,base*p,data))
            c["adaptive"]+=1
        if gcd(g,p)>1:c["fee"]+=1
        if x%p==0:c["hit"]+=1
    print("ordinary fractions",sorted(c.items()))
    assert c['fee'] and c['hit']

def check_centers():
    # No finite-field inversion or prime-power propagation here.  Start at
    # the exact rational center, then use exact Fractions up to the hit limit.
    for i,S in enumerate(remain[:3]):
        H=[F for E in run(400,S) for F in refine_more(E,S,400)]
        E,=pairs(H,S,400);p=S[1]
        def reaches(e,z,k,seen):
            x,y,g=e
            if z.numerator%p==0 or z.denominator%p==0:return set()
            if x%p==0:
                if (z+g*y).numerator%p:return set()
                if k==1:return {seen}
                k-=1
            elif (2*z+g*y).numerator%p==0:seen+=1
            u=z*(z+g*y)/(x*g)
            return set().union(*(reaches(f,u,k,seen) for f in E[e]))
        def live(k):
            return {e:T for e in E if e[0]*e[1]%p
                    if (T:=reaches(e,Fraction(-e[1]*e[2],2),k,0))}
        assert live(2)=={((36,72,216)[i],S[2],1):{1}}
        assert live(4)=={}
        print("rational critical center",p,"pass")

if __name__=='__main__':
    if not __debug__:raise SystemExit("assertions required")
    ordinary_rows()
    check_centers()
