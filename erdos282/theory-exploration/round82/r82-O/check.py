# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R82 diagnostic, independent of the Legendre signs and the proof's case graph."""
from collections import defaultdict, Counter, deque
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import gcd

N=256

def pure(x):
    return not x&(x-1)

def support(x):
    return tuple(p for p in primes if x%p==0)

def check_bridge(x,y,r):
    # Every raw gap r with y|r gives g=r/y.  Enumerate the incoming odd
    # digit n directly modulo 2r. The next raw gap t is residue -x n²/g
    # modulo 2y. No Legendre symbols, squarefree fees, or angular classes.
    g=r//y
    out=set()
    for n in range(1,2*r,2):
        if gcd(n*n,r)!=g:continue
        t=-(x*n*n//g)%(2*y)
        if t and gcd(t,y)==1:out.add(t)
    return out

@lru_cache(None)
def rows(x,y):
    if x%2==y%2 or gcd(x,y)!=1:return ()
    return tuple((r,check_bridge(x,y,r)) for r in range(y,2*x,2*y) if gcd(x,r)==1)

def graph(S):
    H=[x for x in range(2,N+1) if set(factors[x])<=S]
    vertices={}
    target=defaultdict(set)
    for x in H:
        for y in H:
            for r,T in rows(x,y):
                v=x,y,r
                vertices[v]=T
                target[x,r].add(v)
    G={v:set().union(*(target[v[1],t] for t in T)) for v,T in vertices.items()}
    return G

def depth(G):
    # Propagate the lowest earlier dyadic level in a graph with arbitrary cycles.
    start={v:v[0] for v in G if pure(v[0])}
    todo=deque(start)
    high=0
    while todo:
        v=todo.popleft()
        a=start[v]
        if pure(v[1]):high=max(high,v[1].bit_length()-a.bit_length())
        for w in G[v]:
            if start.get(w,N+1)>a:start[w]=a;todo.append(w)
    return high

def audit_graph():
    hist=Counter();examples={};ct=0;verts=arcs=0
    for p,q in combinations(primes,2):
        G=graph({p,q});h=depth(G);ct+=1
        verts+=len(G);arcs+=sum(map(len,G.values()))
        hist[h]+=1;examples.setdefault(h,(p,q))
        eligible=all(t%8 in (1,3) for t in (p,q))
        assert h<=(5 if eligible else 8 if p==3 else 3)
    print("pairs",ct,"vertices",verts,"arcs",arcs,"maximal rise histogram",sorted(hist.items()),examples)

def check_bins():
    # First 20,000 bins, q=7. What happens if one keeps only the window cover,
    # forgetting the center signs? The upper bound 8 is met at this weaker level.
    powers={};z=3
    while z.bit_length()<=20001:
        powers[z.bit_length()-1]=z;z*=3
    q=7;holes=set()
    while q.bit_length()<=20000:
        j=q.bit_length()
        if j not in powers and j-1 in powers:
            a=powers[j-1]
            if 3*q<3*a<4*q:holes.add(j)
        q*=7
    cells=set(powers)|holes
    best=0;at=None
    for j in range(1,20000):
        if j-1 in cells:continue
        k=j
        while k in cells:k+=1
        if k-j>best:best=k-j;at=j
    assert best==8
    print("relaxed bin cover",at,best,"".join("p" if j in powers else "q" for j in range(at,at+best)))

def ordinary():
    F=Fraction(64,1281647);out=[F.numerator]
    for k in range(4):
        n=(F.denominator+F.numerator-1)//F.numerator
        if not n%2:n+=1
        assert Fraction(1,n)<=F<Fraction(1,n-2)
        F-=Fraction(1,n)
        out.append(F.numerator)
    assert out==[64,81,158,243,256]
    print("ordinary 64/1281647",out)

if __name__=="__main__":
    if not __debug__:raise SystemExit("assertions required")
    primes=[p for p in range(3,N+1,2) if all(p%j for j in range(3,p,2))]
    factors=[support(x) for x in range(N+1)]
    ordinary();check_bins();audit_graph()
