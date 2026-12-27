# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Reachable and co-reachable edges in the joint 5/7 graph with reciprocity."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round58/r58-O'))
from wheel import center
from math import gcd
from collections import deque
from functools import lru_cache
if not __debug__:raise RuntimeError()
units=tuple(i for i in range(35) if gcd(i,35)==1)
@lru_cache(None)
def graph(T,d):
    @lru_cache(None)
    def step(i,j,b):
        return {b*r%35 for r in units if ((T+i)*r-b-T-j)%35==0}
    def ok(i,u,v):
        if (u-v)%gcd(2*(T+i),8):return False
        return (105**8)%abs(u*v)!=0 or center(T+i,u,v)
    st={(1,3,z) for b in units for z in step(-2,1,b)}
    edges=set();q=deque(st);good=set()
    while q:
        i,u,b=q.popleft()
        if i==d-1 and ok(i,u,3) and step(i,i+3,b):good.add((i,u,b))
        for v in range(3,-i,-2):
            if i+v>=d or (T+i+v)%3==0 or not ok(i,u,v):continue
            for z in step(i,i+v,b):
                item=(i+v,v,z)
                edges.add(((i,u,b),item))
                if item not in st:q.append(item);st.add(item)
    while True:
        nxt=good|{i for i,j in edges if j in good}
        if nxt==good:break
        good=nxt
    return {(i[0],j[0]) for i,j in edges if j in good}
def lifts():
    for k in range(0,840,20):
        for a in range(19,840,20):
            P=1+k*a;Q=2*P+a;M=P*Q;y=-Q*k-1
            if gcd(M,210)>1 or (M+y)%3!=1:continue
            yield k,a,M,y
def canonical(d):
    w=[*range(1,d-2,3),d-4,d-1]
    return set(zip(w,w[1:]))
if __name__=='__main__':
    for top in (7,10,13,16,19,22):
        ds=range(7,top+1,3);kept=set();edges={d:set() for d in ds}
        for k,a,M,y in lifts():
            z=[graph((M+d*y)%840,d) for d in ds]
            if not all(z):continue
            kept.add((k%7,a%7))
            for d,E in zip(ds,z):edges[d]|=E
        print(top,sorted(kept),{d:sorted(e-canonical(d)) for d,e in edges.items() if e!=canonical(d)})
