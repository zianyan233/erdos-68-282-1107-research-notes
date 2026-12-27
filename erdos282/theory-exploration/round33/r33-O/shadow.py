# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Recurrent actual edges consistent with some alternating shifted shadow."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round32/r32-O'))
from walk import cases,data
from collections import Counter
from functools import lru_cache
if not __debug__:raise RuntimeError()
def test(case):
    i,j,p,X,Z=case
    S,T,M,c,J=data(*case)
    @lru_cache(None)
    def colour(x,y):
        z=x+y+c
        m=J*M
        while m>1 and z%p==0:z//=p;m//=p
        return z,min(M,m)
    N={a:[(a,b) for b in S if (a,b) in T] for a in S}
    F={t:[(u,colour(T[t],T[u])) for u in N[t[1]]] for t in T}
    counter=Counter()
    for v in T:
        if v[::-1] not in T:continue
        G={}
        for parity in range(2):
            w=v if parity else v[::-1]
            for t in T:
                a,m=colour(T[t],T[w])
                G[t,parity]={(u,1-parity) for u,(b,n) in F[t] if (a-b)%min(m,n)==0}
        while True:
            H={t:f&G.keys() for t,f in G.items() if f}
            if G==H:break
            G=H
        for t in G:
            def reaches(u,t):
                todo=[u];seen=set()
                while todo:
                    r=todo.pop()
                    if r==t:return True
                    if r in seen:continue
                    seen.add(r);todo.extend(G[r])
                return False
            base=(v,0)
            if base not in G or not reaches(base,t) or not reaches(t,base):continue
            A={u for u in G[t] if reaches(u,t)}
            if len(A)>1:counter['branch']+=1
            if any(u[0]!=t[0][::-1] for u in A):counter['long']+=1
            if A:counter['recurrent']+=1
    print(i,j,p,counter,flush=True)
if __name__=='__main__':
    for case in cases:test(case)
