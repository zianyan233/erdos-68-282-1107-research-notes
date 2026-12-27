# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Lift alternating p-adic orbit residues and perturb them at the borderline."""
import sys
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round32/r32-O'))
from walk import cases,data,lap,W
if not __debug__:raise RuntimeError()
for i,j,p,X,Z in (cases[k] for k in [0,1,2,4,5]):
    S,T,M,c,J=data(i,j,p,X,Z)
    A=(W[i]*3)[j:]
    e=1 if p==J else 2
    assert J==p**e
    def order(x):
        assert x
        a=0
        while x%p==0:x//=p;a+=1
        return a
    def ang(x,r):return (x//p**order(x))%p**r
    def lift(x,b,m):
        y=lap(A,p,x,m*p)[0]
        d=lap(A,p,x+m,m*p)[0]-y
        t=m//J
        assert not ((b-y)%t or d%t)
        return x+m*((b-y)//t*pow(d//t,-1,p)%p)
    C=Counter()
    for a,b in T:
        if (b,a) not in T:continue
        u,v=T[a,b],T[b,a]
        m=M*J
        while m<p**(5*e+3):
            u,v=lift(u,v,m),lift(v,u,m)
            m*=p
        assert (lap(A,p,u,m)[0]-v)%(m//J)==0
        t=order(u+v+c)
        assert t<=e
        C[t]+=1
        for r in range(1,e+3):
            q=u+p**(t+e+r)
            w=lap(A,p,q,m)[0]
            assert order(w-v)==t+r
            assert order(q+v+c)==order(q+w+c)==t
            assert ang(q+v+c,r)==ang(q+w+c,r)
            assert ang(q+v+c,r+1)!=ang(q+w+c,r+1)
    print(i,j,p,'tail sum orders',sorted(C.items()))
