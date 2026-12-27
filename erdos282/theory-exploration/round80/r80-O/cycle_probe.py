# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""One common actual denominator residue across each 8-row passage."""
from math import gcd
from functools import lru_cache
from collections import defaultdict
from cell import WORDS

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

@lru_cache(None)
def step(m,x,y,b):
    if gcd(x,b,m)!=1:
        return ()
    g=gcd(x,m)
    k=m//g
    if (b+y)%g:
        return ()
    d=(b+y)//g*pow(x//g,-1,k)%k
    return tuple({b*z%m for z in range(d,m,k) if gcd(b*z,y,m)==1})

def graph(m,t):
    out={}
    for b in range(m):
        a=set()
        for i,w in enumerate(WORDS):
            current={b}
            for x,y in zip(w,w[1:]):
                current={d for c in current for d in step(m,(x+t)%m,(y+t)%m,c)}
                if not current:
                    break
            a.update((i,c) for c in current)
        if a:
            out[b]=a
    n=0
    while True:
        dest={c for a in out.values() for i,c in a}
        nex={b:{(i,c) for i,c in a if c in out} for b,a in out.items() if b in dest}
        nex={b:a for b,a in nex.items() if a}
        if nex==out:
            if m in (7,11,13,49):assert n<=3
            return nex
        out=nex
        n+=1

def classes(m):
    R=defaultdict(list)
    for t in range(m):
        G=graph(m,t)
        seen={i for w in G.values() for i,c in w}
        R[''.join(str(i) for i in sorted(seen))].append(t)
    return dict(R)

if __name__=='__main__':
    expected={7:2,49:28,11:4,13:2}
    for m in expected:
        R=classes(m)
        assert len(R[''])==expected[m]
        print(m,R)
    assert classes(7)=={'0':[0],'04':[1],'':[2,3],'45':[4],'024':[5],'01':[6]}
    assert all(3 not in {i for w in graph(49,t).values() for i,c in w} for t in range(49))
