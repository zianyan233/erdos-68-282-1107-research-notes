# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Closed finite certificate generator: no arithmetic mod primes needed for this graph."""
from math import isqrt
from collections import deque,defaultdict
if not __debug__:raise RuntimeError('assertions required')
D=100000
def graph():
    adj=defaultdict(list)
    count=0
    for y in range(1,isqrt(D)+1,2):
        y4=y**4
        for x in range(1,isqrt(D)+1,2):
            k=4*y*(x*x+y*y)
            for z in range(1,isqrt(D)+1,2):
                v=k*z
                if isqrt(y4+v)**2==y4+v or (v<=y4 and isqrt(y4-v)**2==y4-v):
                    if x==y==z:continue
                    adj[x,y].append((y,z));count+=1
    return adj,count
def bound():
    adj,E=graph()
    indeg=defaultdict(int)
    for x,ys in adj.items():
        indeg[x]+=0
        for y in ys:indeg[y]+=1
    q=deque(v for v in indeg if not indeg[v])
    seen=0
    while q:
        v=q.popleft();seen+=1
        for w in adj.get(v,[]):
            indeg[w]-=1
            if indeg[w]==0:q.append(w)
    assert seen==len(indeg)
    # Count including the initial pair-change; isolated vertices cost at most one.
    def score(v):return int(v[0]!=v[1])
    import functools
    @functools.lru_cache(None)
    def route(v):
        return (v,)+max((route(w) for w in adj.get(v,[])),default=(),key=lambda r:sum(map(score,r)))
    top=max(map(route,indeg),key=lambda r:sum(map(score,r)))
    value=sum(map(score,top))
    print('nonloop edges, active vertices, max changes',E,seen,value)
    print('extremal path',top)
    assert (E,seen,value)==(2619,2376,12)
    return value
if __name__=='__main__':bound()
