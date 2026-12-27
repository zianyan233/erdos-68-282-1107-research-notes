# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Adjacent angular colours; finite directed graph over two consecutive input symbols."""
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError()
W=[(8,11,16,13,16,11,8,13),(19,20,29,20,19,34,25,34),(16,19,32,29,26,23,34,29),(23,24,25,36,23,30,37,30),(24,35,36,37,40,27,32,37)]
cases=[(0,6,11,[1,3,6,8],[4,5]),(1,5,19,[3,4,9,10,14,18],[1,8,13,15]),(2,6,19,[4,5],[3,6,11,12,13,15,16,17]),(2,4,29,[9,26],[14,25]),(3,7,37,[1,3,11,13,19,21,25,26,30,32],[]),(4,4,37,[4,6,13,34],[17,22]),(4,0,37,[17,22],[4,6,13,34])]
def lap(A,p,b,M):
    for i in range(8):
        b*=b+A[i+1]
        if not A[i]%p:
            assert b%p==0
            b//=p;M//=p
            if i==3:u=b%p
        else:b=b*pow(A[i],-1,M)%M
    return b%M, (u if A[3]%p==0 else None)
def data(i,j,p,X,Z):
    A=(W[i]*3)[j:]
    h=1 if i==3 else 2
    M=p**h
    if h==1:S=X
    else:
        S=[]
        for x in X:
            for r in range(p):
                b=x+p*r;y=b
                for k in range(3):y=y*(y+A[k+1])*pow(A[k],-1,p*p)%(p*p)
                assert (y+A[4])%p==0 and A[3]==p
                if y*(y+A[4])//p%p in Z:S.append(b)
        assert len(S)==len(X)*len(Z)
    T={}
    for a in S:
        for l in range(p):
            v=a+l*M
            y,_=lap(A,p,v,M*p)
            for b in S:
                if (b-y)%(p*p if (i,j)==(2,6) else p)==0:
                    assert (a,b) not in T
                    T[a,b]=v
    J=p if (i,j)==(2,6) else M
    if J>p:
        for t,v in T.items():
            a,b=t
            good=[v+l*p*M for l in range(p) if lap(A,p,v+l*p*M,M*M)[0]==b]
            assert len(good)==1
            T[t]=good[0]
    return S,T,M,A[1],J
def check(case):
    i,j,p,X,Z=case
    S,T,M,c,J=data(*case)
    stats=Counter()
    for C in range(1,M):
        if C%p==0:continue
        def ok(s,m):
            while s%p==0 and m>1:s//=p;m//=p
            return (s-C)%min(m,M)==0
        V={t for t in T if ok(sum(t)+c,M)}
        if not V:continue
        G={t:{u for u in V if t[1]==u[0] and ok(T[t]+T[u]+c,J*M)} for t in V}
        reach={t:set(G[t]) for t in V}
        for k in V:
            for t in V:
                if k in reach[t]:reach[t].update(reach[k])
        H={t:{u for u in G[t] if t in reach[u]} for t in V}
        for t,F in H.items():
            if len(F)>1:stats['branch']+=1
            if F:stats['nodes']+=1
            if any(u!=t[::-1] for u in F):stats['long']+=1
    print(i,j,p,len(S),len(T),stats)
    assert stats["nodes"]==(64 if (i,j)==(2,6) else len(S)**2) and not stats["branch"] and not stats["long"]
    return stats
if __name__=='__main__':
    for case in cases:check(case)
