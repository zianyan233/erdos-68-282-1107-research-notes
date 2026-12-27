# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Quotient by roots of unity. Test the shortest lifted windows before refining."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round32/r32-O'))
from walk import data,cases
from collections import Counter,defaultdict
if not __debug__:raise RuntimeError()
def trial(case):
    i,j,p,X,Z=case
    S,T,M,c,J=data(*case)
    levels=defaultdict(dict)
    for a,b in T:
        for x in S:
            if (b,x) not in T:continue
            w=(T[a,b]+T[b,x]+c)%(M*J);m=M*J
            if not w: r=1;d=p
            else:
                while w%p==0:w//=p;m//=p
                d=min(m,J*p)
                r=pow(w,p-1,d)
            for C in range(r,J*p,d):
                levels[C].setdefault((a,b),set()).add((b,x))
    count=Counter()
    for c0,G in levels.items():
        while True:
            H={x:y&G.keys() for x,y in G.items() if y}
            if G==H:break
            G=H
        reach={t:set(u) for t,u in G.items()}
        for k in G:
            for t in G:
                if k in reach[t]:reach[t].update(reach[k])
        for t in G:
            F=[u for u in G[t] if t in reach[u]]
            if F:count['recurrent']+=1
            if len(F)>1:count['branch']+=1
            if any(u!=t[::-1] for u in F):count['non-reversal']+=1
    print(i,j,p,count,flush=True)
if __name__=='__main__':
    for k in [0,1,2,4,5]:trial(cases[k])
