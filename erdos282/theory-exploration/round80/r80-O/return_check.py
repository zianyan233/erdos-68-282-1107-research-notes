# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Monic elimination at signed returns. Division-free even at a nonunit row."""
from math import comb,prod
from itertools import product
from cell_reverse import extract

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def expand(x,y,P):
    n=len(P)-1
    Q=[0]*(2*n+1)
    for i,c in enumerate(P):
        for j in range(i+1):
            Q[i+j]+=c*x**(n-i)*comb(i,j)*y**(i-j)
    assert Q[-1]==1
    return Q

def poly(A,z):
    P=[-z,1]
    for x,y in reversed(tuple(zip(A,A[1:]))):
        P=expand(x,y,P)
    return P

def value(P,a,m):
    r=0
    for c in reversed(P):r=(r*a+c)%m
    return r

def simple(P,p):
    def clean(Q):
        while Q and not Q[-1]:Q.pop()
        return Q
    X=[c%p for c in P]
    Y=clean([i*c%p for i,c in enumerate(P)][1:])
    while Y:
        inv=pow(Y[-1],-1,p)
        while len(X)>=len(Y):
            a=X[-1]*inv%p
            for j,c in enumerate(reversed(Y),1):X[-j]=(X[-j]-a*c)%p
            clean(X)
        X,Y=Y,X
    return len(X)==1

def audit():
    n=0
    for length in (1,2,3,4):
        for c in product((-2,-1,1,2),repeat=length):
            for v in (-2,-1,1,2):
                if c[-1]*v<0:continue
                P=poly(c+(0,),-v)
                D=2**length
                assert len(P)==D+1 and sum(map(abs,P))<=3**D
                assert any(simple(P,p) for p in (7,11,13,17,19,23,29,31,37,41,43))
                n+=1
    print(n,"signed turning returns, squarefree certificates")
    # A non-turn may be singular: relative offsets 1,2,-1,0,1.
    P=poly((1,2,-1,0),-1)
    assert value(P,-1,10**6)==0 and sum(c*(-1)**i for i,c in enumerate(P))==0
    assert sum(i*c*(-1)**(i-1) for i,c in enumerate(P) if i)==0
    for w in extract(840):
        A=tuple(h-53 for h in w[1:])
        P=poly(A,-3)
        assert len(P)==129 and sum(map(abs,P))<=15**128
        p=next(p for p in (17,19,23,29,31,37,41,43,47,53,59,61,67,71) if simple(P,p))
        print(w[5:8],"degree",len(P)-1,"simple mod",p)
    # For a nonunit internal x eliminate by direct expansion and verify the identity.
    N=0
    for H in (27,49,81):
        for c in ((1,2,3),(3,-2,1),(1,4,7),(1,4,9)):
            A=tuple(H+r for r in c)+(H,)
            P=poly(A,-1+H*3)
            assert all((a-b)%H==0 for a,b in zip(P,poly(c+(0,),-1)))
            for v in range(1,50):
                u,d=v,1
                for x,y in zip(A,A[1:]):
                    u,d=u*(u+d*y),d*d*x
                assert sum(a*v**j for j,a in enumerate(P))==u-d*(-1+H*3)
                N+=1
    print(N,"integral expansion and specialization tests")

if __name__=="__main__":
    audit()
