# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Find shared simple inverse gaps at a unit cycle and a single paid detour."""
from math import isqrt
from functools import lru_cache


def prime(p):return all(p%d for d in range(2,isqrt(p)+1))


@lru_cache(None)
def roots(p,S):
    ans=[]
    for v in range(1,p):
        b=v
        for x,y,g in S[:-1]:
            if not (2*b+g*y)%p:break
            b=b*(b+g*y)*pow(g*x,-1,p)%p
            if not b:break
        else:
            x,y,g=S[-1]
            if (b+g*y)%p==0:ans.append(v)
    return ans


def cycle(D,P,Q,i=0,k=1):
    H=[D,P,2*D,Q,2*D,P,D,Q]
    F=[1]*8
    if i:
        X=max(P,Q);Z=min(P,Q)
        assert H[i]==X
        H[i+1:i+1]=[2*Z,X]*k
        F[i:i]=[1,3]*k
    return H,F


def ok(p,H,F):
    n=len(H)
    O=[i for i in range(n) if not H[i]%p]
    A=[]
    for i,j in zip(O,O[1:]+[O[0]+n]):
        S=tuple((H[r%n]%p,H[(r+1)%n]%p,F[r%n]) for r in range(i+1,j+1))
        R=roots(p,S)
        if not R:return []
        A.append((S,R))
    return A


def dyad(X,Z):
    t=2-Z
    w=t*(t+2*Z)*pow(X,-1,64)%64
    v=w*(w+3*X)//2*pow(3*Z,-1,32)%32
    return v if not (v*v+X*Z)%32 else None


def search():
    for u in range(5,15):
        D=2**u
        for P in range(D+3,2*D,8):
            if not prime(P):continue
            for Q in range(D+5,2*D,8):
                X,Z=max(P,Q),min(P,Q)
                if Z%3!=1 or 3*X>=4*Z or dyad(X,Z)==None or not prime(Q):continue
                H,F=cycle(D,P,Q)
                if not (ok(P,H,F) and ok(Q,H,F)):continue
                for i in (1,5) if P>Q else (3,7):
                    A,B=cycle(D,P,Q,i)
                    if not (ok(P,A,B) and ok(Q,A,B)):continue
                    print('found',u,D,P,Q,i,'dyadic',dyad(X,Z),'mod3',P%3,Q%3)
                    print('base',ok(P,H,F),ok(Q,H,F))
                    print('detour',ok(P,A,B),ok(Q,A,B))
                    return
        print('tested',u)


if __name__=='__main__':search()

