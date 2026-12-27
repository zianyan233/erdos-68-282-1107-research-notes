# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent finite check. No import of the screen, forward step or original words."""
from math import gcd,isqrt
from itertools import product
from collections import defaultdict
from cell_reverse import extract,pred

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

W=extract(840)

def three(m):
    out=[]
    for t in range(m):
        graph=set()
        for i,w in enumerate(W):
            for end in range(m):
                V={end}
                for x,y in reversed(tuple(zip(w,w[1:]))):
                    V={b for c in V for b in pred((t+x)%m,(t+y)%m,c,m)}
                graph.update((b,i,end) for b in V)
        start=finish=set(range(m))
        for _ in range(3):
            start={c for b,i,c in graph if b in start}
            finish={b for b,i,c in graph if c in finish}
        out.append({i for b,i,c in graph if b in start and c in finish})
    return out

def factor_table(n):
    A=list(range(n+1))
    for i in range(2,isqrt(n)+1):
        if A[i]==i:
            for j in range(i*i,n+1,i):A[j]=i
    def odd(m):
        L=set()
        while m!=1:
            p=A[m]
            if p>2:L.add(p)
            m//=p
        return L
    return odd

def sqrtmod(c,p):
    c%=p
    if not c:return {0}
    if pow(c,(p-1)//2,p)!=1:return set()
    # Compute a root in the degree-two field using the norm of a + sqrt(D).
    a=0
    while True:
        D=(a*a-c)%p
        if pow(D,(p-1)//2,p)==p-1:break
        a+=1
    x,y=1,0
    for bit in bin((p+1)//2)[2:]:
        x,y=(x*x+D*y*y)%p,2*x*y%p
        if bit=='1':x,y=(a*x+D*y)%p,(x+a*y)%p
    assert y==0 and x*x%p==c
    return {x,p-x}

def possible(w,p,h):
    # Directly solve for choices, starting with the last prescribed denominator.
    V={(h-w[-1])%p}
    for a,b in reversed(tuple(zip(w[:-2],w[1:-1]))):
        x,y=a-h,b-h
        assert x%p
        A=set()
        for r in V:
            for z in sqrtmod(y*y+4*x*r,p):
                d=(y+z)*pow(2*x,-1,p)%p
                v=(x*d-y)%p
                assert v*d%p==r
                if v and d:A.add(v)
        V=A
        if not V:return False
    return True

def pair(t,i,j,odd):
    w=W[i]+W[j][1:]
    last={}
    for k,h in enumerate(w[:-1]):
        if h in last:
            for p in odd(t+h):
                if p>13 and not possible(w[last[h]+1:k+2],p,h):return False
        last[h]=k
    return True

def oddrun(t,i,j):
    w=W[i]+W[j][1:]
    B=set(range(1,128,2))
    for x,y in reversed(tuple(zip(w,w[1:]))):
        B={b for c in B for b in pred((t+x)%128,(t+y)%128,c,128) if b%2}
    return bool(B)

def run():
    odd=factor_table(10**6+70)
    menus=[three(m) for m in (49,11,13)]
    print("dead classes", [sum(not s for s in A) for A in menus])
    N=0
    P=defaultdict(set)
    F=[]
    for t in range(120,10**6+1,60):
        keep=set.intersection(*(row[t%len(row)] for row in menus))
        for i in tuple(keep):
            w=W[i]+(56,)
            if any(pow((y-x)*(z-y),(p-1)//2,p)!=1
                   for x,y,z in zip(w,w[1:],w[2:]) for p in odd(t+y)):
                keep.remove(i)
        if not keep:continue
        N+=1
        for i,j in product(sorted(keep),repeat=2):
            if pair(t,i,j,odd):
                P[t].add((i,j))
                if oddrun(t,i,j):F.append((t,i,j))
    assert N==836 and dict(P)=={56040:{(4,0),(0,0)},482040:{(0,0),(0,1)},
                               684060:{(0,0),(0,1)},786000:{(0,0)}}
    assert F==[(684060,0,0),(684060,0,1)]
    assert odd(684118)=={342059}
    assert not possible(W[0][:-1]*3+W[1],342059,58)
    print(N,dict(P),F,"0001 rejected")
if __name__=='__main__':
    run()
