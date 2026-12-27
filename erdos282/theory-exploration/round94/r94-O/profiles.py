# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite checks of the no-three graph using literal square residues."""
from itertools import combinations
from math import gcd,isqrt
from collections import defaultdict


def smooth(P,H):
    V=[1]
    for p in P:
        V2=[]
        for x in V:
            while x<=H:
                V2.append(x)
                x*=p
        V=V2
    return sorted(v for v in V if v>1)


def recurrence(P,H):
    V=smooth([2,*P],H)
    L=defaultdict(list)
    for x in V:
        for y in V:
            if not (x+y)%2 or gcd(x,y)>1:continue
            for t in range(1,isqrt((2*x-1)//y)+1,2):
                if gcd(t,x)==1:L[x].append((x,y,t*t))
    F={}
    for u in V:
        for x,y,g in L[u]:
            m=y*2 if not y%2 else y
            squares={i*i%m for i in range(m) if gcd(i,m)==1}
            F[x,y,g]=[r for r in L[y] if -x*r[1]%m in squares]
    def reach(a):
        B={a};Q=[a]
        while Q:
            v=Q.pop()
            for w in F[v]:
                if w not in B:Q.append(w);B.add(w)
        return B
    cmap={}
    for v,E in F.items():
        C=[t for t in E if v in reach(t)]
        if C:
            assert len(C)==1
            cmap[v]=C[0]
    out=[]
    while cmap:
        t=min(cmap);v=t;S=[]
        while v in cmap:
            x,y,g=v
            assert g==1
            S.append(x);v=cmap.pop(v)
        assert v==t and len(S)==8
        for i,D in enumerate(S):
            A=S[i:]+S[:i]
            X=A[1];Y=A[3]
            if A!=[D,X,2*D,Y,2*D,X,D,Y]:continue
            assert not D&(D-1) and D>=8
            assert D<X<2*D and D<Y<2*D
            assert X%8==3 and Y%8==5
            out.append((D,X,Y))
            break
        else:raise AssertionError(S)
    return len(F),out


def audit(H,N):
    primes=[i for i in range(7,N+1,2) if all(i%j for j in range(2,isqrt(i)+1))]
    count=0;words=[]
    for P in combinations(primes,2):
        n,W=recurrence(P,H)
        count+=n
        words.extend(W)
    print('prime pairs',len(primes)*(len(primes)-1)//2,'vertices',count,
          'cycles',len(words),'smallest',sorted(words)[:6])
    assert (8,11,13) in words
    for t in range(1,5):
        L=set()
        for s in range(5):
            w=s*(s+t)%5
            z=w*(w+2)*pow(t,-1,5)%5
            L.add(z*z%5)
        assert L=={0,4}


if __name__=='__main__':audit(640,83)

