# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Exact local-state search for an unbounded rational square greedy orbit.
State b polynomial pole factors, r = order at infinity.
Profiles d=1,2,... encode t -> T_d(t); output denominator R is a
square times (t-2)^epsilon (t+2)^eta, supporting Pell units.
"""
from search import *
from collections import defaultdict
from fractions import Fraction as F


def rchoices(b,c,h):
    bb=dict(b)
    cc=dict(c)
    fixed=[]
    free=[]
    cost=0
    for n in set(bb)|set(cc):
        e=bb.get(n,0)
        f=cc.get(n,0)
        if e==f:
            free.append((n,e))
            continue
        u=max(e,f)
        cost+=u*deg(n)
        if cost>h or (n>2 and u%2):return
        fixed.append((n,u))
    for extra,v in divisors(tuple(free),max(0,(h+1)//2-cost),h-cost):
        yield tuple(sorted(tuple(fixed)+extra)),v+cost

def coeff(p,k):
    return p[-k-1] if 0<=k<len(p) else 0

def solve(rows,nvars):
    # homogeneous linear equations; projectivize first coordinate to 1
    piv={}
    for row in rows:
        r=list(row)
        for i,f in piv.items():
            k=r[i]
            if k:
                r=[x-k*y for x,y in zip(r,f)]
        i=next((i for i,x in enumerate(r) if x),None)
        if i is None:continue
        if i==nvars-1:return None
        v=[F(x,r[i]) for x in r]
        for j,f in piv.items():
            if f[i]:
                piv[j]=[x-f[i]*y for x,y in zip(f,v)]
        piv[i]=v
    if len(piv)<nvars-1:return ()
    return tuple(-piv[i][-1] for i in range(nvars-1))

@lru_cache(32768)
def P(b):
    return poly(b)


def edge(b,q,d,e):
    h=weight(b);r=weight(q)
    g=weight(e)
    c=pulls(e,d)
    L=maxunion(b,c)
    W=weight(L)
    D=P(complement(L,b))
    E=P(complement(L,c))
    R=P(complement(L,q))
    # A/B - 1/R = G(T)/B'(T), G nonmonic with positive leading.
    rhs=sub(R,D+(0,)*(h-r))
    z=(3*r+2*d-1)//(2*d)
    if z>g:return
    a=[D+(0,)*i for i in range(h-r-1,-1,-1)]
    f=E
    gs=[neg(f)]
    for i in range(g-z):
        f=mul(f,T(d))
        gs.append(neg(f))
    terms=a+gs[::-1]+[neg(rhs)]
    eq=list(zip(*( ((0,)*(W+1-len(t))+t) for t in terms)))
    ans=solve(eq,len(terms))
    if ans is None:return
    if ans==():
        yield "flex"
        return
    A=one+ans[:h-r]
    G=strip(ans[h-r:])
    if not G or G[0]<=0:return
    for n,_ in b:
        if not qr(A,psi(n))[1]:return
    for n,_ in e:
        if not qr(G,psi(n))[1]:return
    u=g+1-len(G)
    if 2*u<g:return
    f=tuple(F(x,G[0]) for x in G)
    yield (b,A),(e,f),G[0]


