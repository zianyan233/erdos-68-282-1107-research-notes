# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Actual integer odd-greedy seeds for every finite number of pure laps at 684060."""
from math import prod,gcd
from cell_search import WORDS,roots,factors

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

W=tuple(684060+x for x in WORDS[0][:-1])
P=tuple(sorted({p for x in W for p in factors(x)}))
R=prod(max(factors(x)) for x in W)
assert len(P)==5 and all(x//max(factors(x)) in (1,2,4) for x in W)
assert R==749670988678098233625124106011263057775105433

def ways(p,a,b,goal):
    """Possible residues at a leading through unit rows a,...,b-1 to goal at b."""
    B={goal%p}
    for k in range(b-1,a-1,-1):
        x,y=W[k%8],W[(k+1)%8]
        assert x%p
        B={u for c in B for s in roots(y*y+4*x*c,p) if (u:=(s-y)*((p+1)//2)%p)}
        assert all((2*u+y)%p for u in B)
    return B

def menu():
    expect={684113:[1,8],171029:[2,8,2],684119:[4,2,2],684121:[6,2],342061:[2,2,4]}
    for p in P:
        hits=[i for i,x in enumerate(W) if not x%p]
        J=hits+[8+hits[0]]
        C=[len(ways(p,i+1,j,-W[(j+1)%8])) for i,j in zip([-1]+J,J)]
        assert C==expect[p]
        print(p,"hits",hits,"prefix & transitions",C)
    p=W[0]
    Z={0}
    for k in range(7,0,-1):
        x,y=W[k],W[(k+1)%8]
        Z={(s-y)*((p+1)//2)%p for c in Z for s in roots(y*y+4*x*c,p)}
    assert len(Z)==18
    print("final nonunit exclusions",len(Z),"R",R)

def lift(v,x,y,w,p,m):
    """Unique lift through v(v+y) = x w, with v a given simple root mod p."""
    assert not (v*(v+y)-x*w)%p and (2*v+y)%p
    u=p
    while u<m:
        u=min(u*u,m)
        v=(v-(v*(v+y)-x*w)*pow(2*v+y,-1,u))%u
    assert not (v*(v+y)-x*w)%m
    return v

def local(p,L):
    J=[j for j in range(8*L+1) if W[j%8]%p==0]
    m=p
    v=-W[(J[-1]+1)%8]%p
    for i,j in reversed(list(zip([-1]+J,J))):
        b=min(ways(p,i+1,j,v))
        A=[]
        for k in range(i+1,j):
            x,y=W[k%8],W[(k+1)%8]
            A.append((b,x,y))
            b=b*(b+y)*pow(x,-1,p)%p
        assert b==v%p
        for b,x,y in reversed(A):
            v=lift(b,x,y,v,p,m)
        if i>=0:
            m*=p
            y=W[(i+1)%8]
            v=lift(-y%p,W[i%8],y,v,p,m)
    assert m==p**len(J)
    return v,m

def seed(L):
    assert L>=1
    b,M=15,30
    for p in P:
        v,m=local(p,L)
        b+=M*((v-b)*pow(M,-1,m)%m)
        M*=m
    assert 0<b<M==30*W[0]*R**L
    if b<3*max(W):b+=M
    return b

if __name__=='__main__':
    menu()
    for L in (1,2,10):
        print("laps",L,"initial denominator",seed(L))
