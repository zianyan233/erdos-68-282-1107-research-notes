# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R101 independent word polynomial and interval checks."""
from fractions import Fraction as F
from math import gcd
from collections import defaultdict
from functools import lru_cache

def greedy(x,b,n):
    for _ in range(n):
        if x==1:break
        d=-(-b//x)
        if not d%2:d+=1
        r=x*d-b
        g=gcd(r,b*d)
        assert 0<r<2*x and gcd(x,r)==1 and g==gcd(r,b*b)
        yield x,b,r,g
        x=r//g
        b=b*d//g

def poly(row):
    # List coefficients low to high for the numerator polynomial and
    # a common integer denominator, retaining all nonsimplified factors.
    U=[0,1];V=1
    for x,b,r,g in row:
        yield [2*U[0]+r*V]+[2*c for c in U[1:]],V
        M=[0]*(2*len(U)-1)
        for i,A in enumerate(U):
            M[i]+=r*V*A
            for j,B in enumerate(U):M[i+j]+=A*B
        U=M
        V*=V*x*g

def horner(c,t):
    s=0
    for a in reversed(c):s=s*t+a
    return s

def valuation(n,p):
    assert n
    a=0
    while n%p==0:n//=p;a+=1
    return a

def test():
    tot=ind=pairs=charged=0
    primes=(2,3,5,7,11,13,17,19,23,29,31)
    R=defaultdict(set)
    for A in (3,4,7,10,19):
        for b in range(3*A+(1 if A%2==0 else 2),4000,2):
            if gcd(A,b)>1:continue
            w=list(greedy(A,b,5))
            tot+=1
            cprod=F(1)
            for i,((x,z,r,g),(P,V)) in enumerate(zip(w,poly(w))):
                ind+=1
                charged+=g!=1
                Pt=horner(P,b)
                dPt=horner([k*P[k] for k in range(1,len(P))],b)
                assert len(P)==2**i+1 and Pt==(2*z+r)*V
                assert F(dPt,V)==2*cprod
                for p in primes:
                    energy=valuation(Pt,p)-valuation(dPt,p)
                    target=valuation(2*z+r,p)-valuation(2,p)+sum(
                           valuation(a*h,p)-valuation(2*u+s,p)
                           for a,u,s,h in w[:i])
                    assert energy==target
                    if energy>=2:
                        key=(A,p,tuple((a,s,h) for a,u,s,h in w[:i+1]))
                        R[key].add(b%(p*p))
                cprod*=F(2*z+r,x*g)
                # Displacement divisibility for every later actual row.
                u,v=-r*r,4*x*g
                for a,t,s,h in w[i+1:]:
                    pairs+=1
                    assert (v*t-u)%((2*z+r)**2)==0
                    N=2*u+s*v
                    assert N and N%gcd((2*z+r)**2,2*t+s)==0
                    u,v=u*(u+s*v),a*h*v*v
    assert all(len(S)<=2**(len(k[-1])-1) for k,S in R.items())
    print('ordinary seeds',tot,'polynomial/derivative checks',ind,'nonunit fees',charged,
          'pair checks',pairs,'occupied two-digit menus',len(R))
    print('max classes by degree',[(1<<i,max([len(S) for k,S in R.items() if len(k[-1])==i+1],default=0))
          for i in range(5)])

def model():
    for m in [1,2,3,8,16,32,64,128]:
        v={j*(j+1)//2:1<<(j-1) for j in range(1,m+1)}
        S=1
        for i,w in v.items():
            assert w==S
            assert all(min(w,u)<=2**(i-j) for j,u in v.items() if j<i)
            S+=w
        assert S==2**m
        n=max(v)+1
        assert m*m<=2*n<=(m+1)**2
    print('abstract sharpness clock',n,'rows: log2 final budget',m)

if __name__=='__main__':
    test()
    model()

