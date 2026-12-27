# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Lift through the actual word, compare neighboring first digits; no imports from research."""
from itertools import product
if not __debug__:raise RuntimeError()
W=[(8,11,16,13,16,11,8,13),(19,20,29,20,19,34,25,34),(16,19,32,29,26,23,34,29),(23,24,25,36,23,30,37,30),(24,35,36,37,40,27,32,37)]
def steps(A,j,p):
    return next(d for d in range(1,9) if not A[j+d-1]%p)
def images(A,j,p):
    n=steps(A,j,p)
    R={}
    for b in range(1,p*p):
        y=b
        for k in range(j,j+n):
            if not y%p:break
            y=y*(y+A[k+1])
            if k==j+n-1:
                if y%p:break
                y=(y//p)*pow(A[k]//p,-1,p)%p
            else:y=y*pow(A[k],-1,p*p)%(p*p)
        else:R.setdefault(b%p,[]).append(y)
    return R
def fromlast(A,j,p):
    # forward from a free digit after last division, constrain through next
    d=next(d for d in range(1,9) if not A[8+j-d]%p)
    R=set()
    for x in range(1,p):
        y=x
        for k in range(9+j-d,8+j):
            y=y*(y+A[k+1])*pow(A[k],-1,p)%p
        if y:R.add(y)
    return R
def valid(A,j,p):
    n=steps(A,j,p)
    R={}
    for x in fromlast(A,j,p):
        y=x
        for k in range(j,j+n-1):y=y*(y+A[k+1])*pow(A[k],-1,p)%p
        if y and (y+A[j+n])%p==0:R[x]=y
    return set(R)
for i,j,p in [(0,6,11),(1,5,19),(2,6,19),(2,4,29),(3,7,37),(4,4,37),(4,0,37)]:
    A=W[i]*3
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if q==p or all(a%q for a in A):continue
        S=valid(A,j,q)
        if (i,q)==(4,7):
            assert {z for L in images(A,2,q).values() for z in L}=={6}
            if j==4:
                y=6
                for k in (2,3):y=y*(y+A[k+1])*pow(A[k],-1,q)%q
                S={y}
        if (i,j,q)==(2,6,23):
            assert {z for L in images(A,6,q).values() for z in L}=={19}
            S={19}
        if (i,j,q)==(2,4,19):continue
        assert S and all((x+y+A[j+1])%q for x,y in product(S,repeat=2)),(i,j,q,S)
    t=(j+steps(A,j,p))%8
    def reg(j):
        R=images(A,j,p)
        Z=valid(A,(j+steps(A,j,p))%8,p)
        out={}
        for x,L in R.items():
            if x not in valid(A,j,p):continue
            if len(set(L))==1:
                assert not (set(L)&Z)
                continue
            assert len(set(L))==p
            out[x]={v:x+k*p for k,v in enumerate(L)}
        return out
    X=reg(j);Z=reg(t)
    print(i,j,p,{x:(L[1]-L[0])//p%p for x,L in X.items()},'inverse slopes')
    c=A[j+1]
    for x in X:
        assert (2*x+c)%p
        y=(-x-c)%p
        if y not in X:continue
        if i==4 and j==0:continue
        successors=Z if i!=3 else [x,y]
        pairs=set()
        for a,b in product(successors,repeat=2):
            if a==b:continue
            s=X[x][a]+X[y][b]+c
            assert s%p==0 and s%(p*p)!=0
            if (s//p-2*x-c)%p==0:pairs.add((a,b))
        if (i,j)==(2,6):
            assert pairs=={(6,11),(11,16),(12,17),(17,3)}
            def tr(x):
                for k in (2,3):x=x*(x+A[k+1])*pow(A[k],-1,19)%19
                return x
            assert all((tr(a)+tr(b)+23)%19 for a,b in pairs|{(z,z) for z in Z})
        else:assert not pairs
        if i in (0,1) or (i,j)==(2,4):
            for u in Z:
                for a,b in ((x,y),(y,x)):
                    assert (Z[u][a]-Z[u][b])%p==0
                    ang=(Z[u][a]-Z[u][b])//p*(X[x][1]-X[x][0])//p
                    assert (ang-2*x-c)%p
print('PASS direct residue lifts and projected contamination')
