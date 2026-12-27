# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Weighted local relaxation for climbs when 3,p divide the reduced denominator."""
from collections import deque
from math import gcd
def test(p,K=8):
    M=3*p*K
    vertices=[(a,b) for a in range(M) if a%3 and a%p for b in range(K) if gcd(b,K)==1]
    dist=dict.fromkeys(vertices,0)
    size=len(vertices)
    depth=dict.fromkeys(vertices,0)
    queue=deque(vertices);pending=set(vertices)
    pred={}
    while queue:
        v=queue.popleft();pending.remove(v)
        a,b=v
        # For each choice residue, only the top congruent rises matter.
        for n in range(K):
            if gcd(n,K)>1:continue
            s=3-(3-(a*n-b-a))%K
            for delta in range(s,max(s-M,-dist[v]),-K):
                w=((a+delta)%M,b*n%K)
                if w not in dist or dist[w]>=dist[v]+delta:continue
                dist[w]=dist[v]+delta;depth[w]=depth[v]+1;pred[w]=(v,delta)
                if depth[w]>=size:
                    seen={};path=[]
                    while w not in seen:
                        seen[w]=len(path)
                        v0,d=pred[w];path.append(d);w=v0
                    cycle=path[seen[w]:][::-1]
                    assert sum(cycle)>0 and sum(cycle)%M==0
                    return 'cycle',sum(cycle),len(cycle),sorted(set(cycle))
                if w not in pending:queue.append(w);pending.add(w)
    return 'bounded',max(dist.values())
if __name__=='__main__':
    for p in (5,7,11,13,17,19,23):
        print(p,test(p),flush=True)
