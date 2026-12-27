# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Local finite red team, not a survival test."""
from math import gcd,isqrt
from collections import Counter
from itertools import product

def prime(q):
    return q>1 and all(q%d for d in range(2,isqrt(q)+1))

def pp(x):
    if x<2 or x%2==0:return 0
    q=next((d for d in range(3,isqrt(x)+1,2) if x%d==0),x)
    while x%q==0:x//=q
    return q if x==1 else 0

def replay(x,b):
    n=(b+x-1)//x
    if not n%2:n+=1
    r=x*n-b
    g=gcd(b*n,r)
    return r//g,b*n//g,g

def odd_start():
    tot=Counter()
    for X in range(17,201,2):
        if not prime(X):continue
        for b in range(3*X+2,20001,2):
            if b%X==0:continue
            A,d,g=replay(X,b)
            C,e,h=replay(A,d)
            if C==1:continue
            L,f,t=replay(C,e)
            Z=A
            while Z%2==0:Z//=2
            if Z>1:
                if not pp(Z) or C!=X:continue
                assert g*h==3 and A==2*Z and X<4*Z<4*X
                assert (b+g*A)%X==(b*b+3*X*X)%Z==0
                tot['nonpure']+=1
            else:
                assert C!=X and C!=3*X
                Z=C
                if not pp(Z) or Z%X==0:continue
                M=L
                while M%2==0:M//=2
                if M not in (1,X):continue
                assert (b+g*A)%X==((b*(b+g*A))**2+h*t*g*g*A*L*X*X)%Z==0
                tot['pure']+=1
                if not prime(Z):
                    tot['power']+=1
                    if not (2*b+g*A)%pp(Z):tot['singular']+=1
    assert min(tot[k] for k in ('pure','nonpure','power','singular'))>0
    print('first 3 rows',dict(tot))

def passages(L,R,V):
    for U in V:
        if not R<2*U<4*L:continue
        for g in range(1,(2*L-1)//U+1,2):
            for h in range(1,(2*U-1)//R+1,2):
                if (g*h*L*R+1)%gcd(8,2*U)==0:yield U,g,h

def tabulate(N):
    powers=[2**j for j in range(1,(8*N).bit_length()+1)]
    primes=[x for x in range(17,N+1,2) if prime(x)]
    partners=[z for z in range(17,4*N,2) if pp(z)>16]
    hist=Counter()
    critical=Counter()
    # Look for a critical residue by advancing the center with an actual
    # forward chain, independently of the displacement polynomials.
    def gap(X,path):
        heads,fees=zip(*path)
        assert heads[-2]%X==0 and all(x%X for x in heads[:-2])
        for i in range(len(heads)-3):
            x=heads[i:]
            f=fees[i:]
            b=-f[0]*x[1]*pow(2,-1,X)%X
            for u,y,g in zip(x,x[1:-1],f):
                b=b*(b+g*y)*pow(g*u,-1,X)%X
            reached=(b+f[-2]*x[-1])%X==0
            if len(x)==4:
                a,c,H,w=x
                g,h,t,_=f
                P=g*g*c**3+16*h*t*a*a*w
                kind='7' if len(heads)==4 else '8b'
            else:
                a,b,c,H,w=x
                g,h,t,v,_=f
                P=g*g*b*b*(g*b*b-4*h*a*c)**2+256*h*h*t*v*a**4*c*w
                kind='8a'
            assert P>0 and reached==(P%X==0)
            critical[kind,reached]+=1

    for X in primes:
        for Z in partners:
            if X==Z or not X<4*Z<16*X:continue
            A=list(passages(X,Z,powers))
            B=list(passages(Z,X,powers))
            assert len(A)*len(B)<=4
            hist[len(A),len(B)]+=1
            if X>313:continue
            p=list(passages(X,X,[2*Z]))
            q=list(passages(Z,Z,[2*X]))
            assert len(p)+len(q)<=1
            for U,g,h in p+q:assert g*h==3
            for (U,g,h),(V,t,v),(W,k,l) in product(A,B,A+p):
                gap(X,[(U,h),(Z,t),(V,v),(X,k),(W,l)])
            for (Y,t,v),(U,g,h) in product(q,A):
                gap(X,[(U,h),(Z,t),(Y,v),(Z,0)])
            for (Y,t,v),(V,g,h),(W,k,l) in product(q,B,A):
                gap(X,[(Z,g),(V,h),(X,k),(W,l)])
    assert hist[4,1] and hist[2,2] and hist[1,4]
    for k in ('7','8a','8b'):assert critical[k,True] and critical[k,False]
    print('pairs',sum(hist.values()),'transition counts',dict(sorted(hist.items())))
    print('polynomials',dict(sorted(critical.items())))

if __name__=='__main__':
    odd_start()
    tabulate(2000)

