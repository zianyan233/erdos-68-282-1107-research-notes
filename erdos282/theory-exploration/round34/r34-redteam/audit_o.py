# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Direct final-window scan, no preliminary colour pruning or production lift code."""
from pathlib import Path
from itertools import product
from functools import lru_cache
from collections import defaultdict
import ast
if not __debug__:raise RuntimeError()
source=Path(__file__).resolve().parents[4]/"math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-21/atg-witt-jets-and-carries/experiments/residues.py"
W=ast.literal_eval(next(line.split('=',1)[1] for line in source.read_text().splitlines() if line.startswith('WORDS =')))
def audit(i,j,p,U,V,expected):
    A=(W[i]*2)[j:]
    e=1 if i in [2,3] else 2
    r=1 if i==3 else 2
    length=4 if i==3 else 3
    def forward(x,N,steps=8):
        for t in range(steps):
            if not x%p or not (2*x+A[t+1])%p:return -1
            x*=x+A[t+1]
            a=A[t]
            if not a%p:
                if x%p:return -1
                x//=p;N//=p;a//=p
            x=x*pow(a,-1,N)%N
        return x
    S=U if r==1 else [x+p*k for x in U for k in range(p) if forward(x+p*k,p*p,4) in V]
    assert len(S)==len(U)*(len(V) or 1)
    @lru_cache(None)
    def back(t):
        if len(t)==1:return t[0]
        y=back(t[1:])
        if y<0:return -1
        x=t[0]
        for power in range(r,r+e*(len(t)-1)):
            q=p**power
            good=[z for z in range(x,p*q,q) if forward(z,p*q)==y%(p*q//(p**e))]
            if not good:return -1
            assert len(good)==1
            x=good[0]
        return x
    N=p**(r+e*(length-1))
    R=p**(e+1)
    D=defaultdict(lambda:defaultdict(set))
    for w in product(S,repeat=length+1):
        t,u=w[:-1],w[1:]
        a,b=back(t),back(u)
        if min(a,b)<0:continue
        z=(a+b+A[1])%N
        if not z:d=1;k=1
        else:
            d=N
            while z%p==0:z//=p;d//=p
            d=min(d,R);k=pow(z,p-1,d)
        for col in range(k,R,max(d,p)):D[col][t].add(u)
    nodes=0
    for col,G in D.items():
        # Remove sources and sinks until stable, then test remaining edges for a return.
        while True:
            active={u for outs in G.values() for u in outs}&G.keys()
            H={x:G[x]&active for x in active if G[x]&active}
            if H==G:break
            G=H
        for t in G:
            seen=set();todo=list(G[t])
            while todo:
                u=todo.pop()
                if u not in seen:
                    seen.add(u);todo.extend(G[u])
            if t in seen:
                nodes+=1
                assert t[0]==t[2]
    print('final layer',i,j,len(S),nodes)
    assert nodes==expected
audit(0,6,11,[1,3,6,8],[4,5],64)
audit(1,5,19,[3,4,9,10,14,18],[1,8,13,15],576)
audit(2,6,19,[4,5],[3,6,11,12,13,15,16,17],64)
audit(3,7,37,[1,3,11,13,19,21,25,26,30,32],[],100)
audit(4,4,37,[4,6,13,34],[17,22],64)
