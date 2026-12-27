# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact simultaneous-shift arithmetic, not a primality or asymptotics test."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial,prod,comb
if not __debug__: raise RuntimeError('assertions required')
def prime(p):return p>=2 and all(p%k for k in range(2,p))
def offsets(r,M,a):
    t=[a+M*((1<<(r-1))-(1<<(r-1-i))) for i in range(r)]
    assert len(set(t))==r
    assert all(t[j+1]-t[j]==M+t[-1]-t[j+1] for j in range(r-1))
    return t
def check():
    tests=0
    for s in range(1,7):
        r=2*s+2
        M=13*factorial(r)
        t=offsets(r,M,1)
        assert all(x%13==1 for x in t)
        for p in range(2,201):
            if not prime(p):continue
            assert len({x%p for x in t})<p
            if p<=r:continue
            no=(1-F(1,p))**r
            lower=(1-F(r,p))/no
            assert 0<lower<=1 and lower<=(1-F(1,p))**(1-r)
            assert 1-lower<=F(comb(r,2),p*p)/no
            assert 1-(no+r*F(1,p)*(1-F(1,p))**(r-1))<=F(comb(r,2),p*p)
            tests+=1
        for k in range(2,r+1):
            for sub in combinations(t,k):
                assert sub[1]-sub[0]>=M+sub[-1]-sub[1]
    print("PASS: six shift menus; CRT inequalities",tests)
    # Noncolliding local law after retaining only order 0, 1, or >=2
    for r in (4,6,8,10,12,14):
        p=17
        pairs={}
        for n in range(p*p):
            a=tuple(0 if (n+j)%p else 1+int((n+j)%(p*p)==0) for j in range(r))
            pairs[a]=pairs.get(a,0)+1
        assert len(pairs)==1+2*r
        for a,freq in pairs.items():
            marg=prod([1-F(1,p),F(p-1,p*p),F(1,p*p)][x] for x in a)
            assert F(freq,p*p)/marg==((1-F(r,p))/(1-F(1,p))**r if not any(a) else (1-F(1,p))**(1-r))
    print('PASS: exact shifted valuations at 17; all zero and single positive ratios')
if __name__=='__main__':check()
