# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Pair graph for bounded deficits, label and residue relaxation."""
from functools import lru_cache
from math import gcd,prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"round81/r81-O"))
from certificate import components,induce

@lru_cache(None)
def char(a,b):
    r=1
    while a:
        if a%2==0:
            a//=2
            if b%8 in (3,5):r=-r
        else:
            if a%4==b%4==3:r=-r
            a,b=b%a,a
    return r if b==1 else 0

def primes(k):return tuple(p for p in range(3,k+1,2) if all(p%j for j in range(3,p,2)))
def graph(K):
    P=primes(K);M=8*prod(P)
    A={}
    @lru_cache(None)
    def valid(x,r):
        return all(x%p or pow(r,(p-1)//2,p)==1 for p in P)
    for x in range(1,M,2):
        for a in range(-x%4,K+1,4):
            if gcd(x,a)>1:continue
            V=set()
            for u in range(1,K//2+1):
                if char(a*u,x)!=1 or not valid(x,a*u):continue
                m=x-u
                for v in range(x%(4 if m%2 else 8),K+1,4 if m%2 else 8):
                    z=(4*m-v)%M
                    if gcd(z,v)!=1 or not valid(m,u*v):continue
                    y=m%M or M
                    if char(u*v,y//(y&-y))!=1:continue
                    V.add((z,v))
            if V:A[x,a]=V
    return {e:{v for v in T if v in A} for e,T in A.items()},M

def word(e,f,M,K):
    x,a=e;z,v=f
    A=[u for u in range(1,K//2+1) if (4*(x-u)-v-z)%M==0]
    assert len(A)==1
    return A[0],v

def lift(E,M,K,p):
    G={}
    S=set(range(p))
    for e,T in E.items():
        x,a=e
        for b in range(p):
            V=set()
            for f in T:
                z,v=f;u,v=word(e,f,M,K)
                y=2*(x-u)
                if x%p:A={(b*(b+y)*pow(x,-1,p))%p}
                elif (b+y)%p==0:A=S
                else:continue
                for t in A:
                    if y%p:B={t*(t+z)*pow(y,-1,p)%p}
                    elif (t+z)%p==0:B=S
                    else:continue
                    V.update((f,w) for w in B if w or z%p)
            if V:G[e,b]=V
    C=components(G)
    return {frozenset((v[0],w[0]) for v in U for w in G[v]&U) for U in C}

def shrink(E,M,K):
    for p in primes(K):
        A=lift(E,M,K,p)
        if not A:return
        if max(map(len,A))==sum(map(len,E.values())):continue
        for H in A:
            if any(H<L for L in A):continue
            V={}
            for v,w in H:V.setdefault(v,set()).add(w)
            yield from shrink(V,M,K)
        return
    yield E

def check():
    if not __debug__:raise SystemExit("assertions required")
    K=16
    E,M=graph(K)
    C=components(E)
    print("initial",M,len(E),sum(map(len,E.values())),sorted(map(len,C)))
    A=[G for U in C for G in shrink(induce(E,U),M,K)]
    sizes=sorted((len(F),sum(map(len,F.values()))) for F in A)
    print("stable",sizes)
    labels={(e[1],*word(e,f,M,K)) for F in A for e,T in F.items() for f in T}
    print("labels",sorted(labels))
    assert labels=={(1,4,15),(3,2,9),(3,4,1),(5,2,3),(9,4,15),(15,5,5)}
    assert sizes==[(5,6),(15,18)]
    # The sum on a lap from u=4,v=15 is the same on both branches.
    assert 4*2+9==4*4+1==17
    c=64*31+16*25+4*11+17
    assert c==2445 and c%17 and 256%17==1
    # The fixed (2,3) phase must hit m=0 mod 17.
    for x in range(17):
        orbit={(x-j*c)%17 for j in range(17)}
        assert len(orbit)==17
        assert any((16*z-4*31-25-2)%17==0 for z in orbit)
    assert all(i*i%17!=6 for i in range(17))
    print("direct modulo 17 obstruction PASS")

if __name__=="__main__":check()
