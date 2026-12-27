# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent backward path and denominator checks, no imports from the graph code."""
from math import gcd
from functools import lru_cache
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def good(Y,a,b):
    if (a-b)%gcd(2*Y,8):
        return False
    # Evaluate the Jacobi symbol directly on the actual odd part of a positive lift.
    z=Y
    while z%2==0:
        z//=2
    sign=-1 if a*b<0 and z%4==3 else 1
    n=abs(a*b)
    for p in (3,5,7):
        while n%p==0:
            n//=p
            if z%p==0:sign=0
            elif pow(z,(p-1)//2,p)!=1:sign=-sign
            if z%4==p%4==3:sign=-sign
    return n!=1 or sign==1

def extract(t):
    H=[x for x in range(8,69) if x%3 and x%5]
    S={x:[y for y in H if (x-y)%2 and y-x<=3] for x in H}
    E={(x,y) for x in H for y in S[x]}
    assert len(E)==308
    rear={(x,y):{(y,z) for z in S[y] if good(t+y,y-x,z-y)} for x,y in E}
    L=R=E
    for i in range(26):
        L=set().union(*(rear[e] for e in L))
        R={e for e in E if rear[e]&R}
    both=L&R
    assert len(both)==15
    paths={(x,y) for x,y in both}
    for k in range(8):
        paths={w+(z,) for w in paths for y,z in rear[w[-2:]]&both}
    assert all(53 in w[:8] for w in paths)
    W={w[:9] for w in paths if w[0]==53}
    assert all(w[0:5]==(53,56,59,62,61) and w[8]==53 for w in W)
    assert {w[5:8] for w in W}=={(a,b,c) for a,b in ((62,59),(64,59),(64,67)) for c in (56,58)}
    return tuple(sorted(W))

@lru_cache(None)
def pred(x,y,c,m):
    ans=set()
    for z in range(m):
        b=(x*z-y)%m
        if b*z%m==c and gcd(x,b,m)==gcd(y,c,m)==1:
            ans.add(b)
    return ans

def check(m,W):
    menus=defaultdict(list)
    for t in range(m):
        E=set()
        for j,w in enumerate(W):
            for c in range(m):
                prev={c}
                for x,y in reversed(list(zip(w,w[1:]))):
                    prev={b for u in prev for b in pred((t+x)%m,(t+y)%m,u,m)}
                E.update((b,c,j) for b in prev)
        # Identify cycles and all possible bridges using transitive closure.
        S=[set() for _ in range(m)]
        for b,c,j in E:S[b].add(c)
        for k in range(m):
            for b in range(m):
                if k in S[b]:S[b]|=S[k]
        cyc={v for v in range(m) if v in S[v]}
        entered=set().union(*(S[v] for v in cyc))
        leaves={v for v in range(m) if S[v]&cyc}
        found={j for b,c,j in E if b in entered and c in leaves}
        menus[''.join(map(str,sorted(found)))].append(t)
    return dict(menus)

if __name__=='__main__':
    W=extract(840)
    for t in range(840,3360,60):assert extract(t)==W
    print("independent core:",len(W),"words")
    for m,dead in ((7,2),(49,28),(11,4),(13,2)):
        G=check(m,W)
        assert len(G[''])==dead
        if m==7:assert G=={'0':[0],'04':[1],'':[2,3],'45':[4],'024':[5],'01':[6]}
        print(m,G)
