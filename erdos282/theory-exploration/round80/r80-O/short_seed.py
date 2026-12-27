# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Smallest three-lap marked seed, without enumerating the 1.65 trillion products."""
from bisect import bisect_left
from math import prod
from cell_lift import W,P,R,ways,lift

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def all_local(p,L):
    J=[j for j in range(8*L+1) if W[j%8]%p==0]
    m=p
    S={-W[(J[-1]+1)%8]%p}
    for i,j in reversed(list(zip([-1]+J,J))):
        G=set()
        for start in ways(p,i+1,j,-W[(j+1)%8]):
            A=[]
            b=start
            for k in range(i+1,j):
                x,y=W[k%8],W[(k+1)%8]
                A.append((b,x,y))
                b=b*(b+y)*pow(x,-1,p)%p
            for v in S:
                assert b==v%p
                for r,x,y in reversed(A):
                    v=lift(r,x,y,v,p,m)
                if i>=0:
                    y=W[(i+1)%8]
                    v=lift(-y%p,W[i%8],y,v,p,m*p)
                G.add(v)
        S=G
        if i>=0:m*=p
    assert m==p**len(J)
    return m,S

def partitions(L):
    data={p:all_local(p,L) for p in P}
    assert prod(len(S) for m,S in data.values())==3*8192**L
    M=30*W[0]*R**L
    def part(p):
        n,S=data[p]
        e=M//n*pow(M//n,-1,n)
        return [(e*z)%M for z in S]
    A=part(171029)
    B=part(342061)
    C=part(684113)
    D=part(684119)
    E=part(684121)
    return M,((a+b)%M for a in A for b in B),((c+d+e+M//2)%M for c in C for d in D for e in E)

def smallest(L):
    M,X,Y=partitions(L)
    A=sorted(X)
    low=M
    for b in Y:
        i=bisect_left(A,M-b)
        r=A[i]+b-M if i<len(A) else A[0]+b
        if r<low:low=r
    assert 3*max(W)<low<M and low%30==15
    return low

if __name__=="__main__":
    for L in (1,2,3):
        z=smallest(L)
        print(L,3*8192**L,len(str(z)),z)
