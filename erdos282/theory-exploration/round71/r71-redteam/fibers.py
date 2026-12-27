# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact axis-fiber divisibility and shape normalization; no subspace solver."""
from math import gcd,lcm,isqrt
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
if not __debug__:raise RuntimeError
def mul(x,y,d):
    return x[0]*y[0]+d*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def root(M,V):
    return 1+isqrt((M*M-1)//V)
def shape(M,V):
    n=root(M,V);g=gcd(M,n)
    s,t=M//g,n//g
    U=t*t*V-s*s
    if U==0:return
    M1=lcm(M,n);m=root(M1,U);h=gcd(M1,m)
    S,T=M1//h,m//h
    Z=T*T*U-S*S
    if Z==0:return
    return n,m,s,t,S,T,U,Z
rows=scaled=0
for V in range(2,66):
    for M in range(50,651):
        f=shape(M,V)
        if not f:continue
        n,m,s,t,S,T,U,Z=f
        q=gcd(n,m,M)
        assert shape(M//q,V)==(n//q,m//q,s,t,S,T,U,Z)
        assert M==q*s*(S//gcd(S,s*t))
        X=mul((s,t),(s,t),V)
        X=mul(X,X,V)
        Y=mul((S,T),(S,T),U)
        assert (X[0]-U*U)%(s*t)==X[1]%(s*t)==0
        assert (Y[0]-Z)%S==Y[1]%S==0
        assert X[0]**2-V*X[1]**2==U**4
        assert Y[0]**2-U*Y[1]**2==Z**2
        rows+=1;scaled+=q>1
print('strict shapes counted with multiplicity; rescalings',rows,scaled)
# Build two distinct elements with same norm by independent Pell rotations.
pairs=nontrivial=0
for d,a,b in ((2,3,2),(3,2,1),(5,9,4),(6,5,2),(7,8,3),(10,19,6)):
    for Z0 in range(1,9):
        s,t=Z0,Z0+1;U=d*t*t-s*s
        r=[]
        for j in range(10):
            s,t=mul((s,t),(a,b),d)
            y=mul((s,t),(s,t),d)
            r.append((s,t,y,mul(y,y,d)))
        for (s,t,y,x),(S,T,Y,X) in combinations(r,2):
            for p,q,r1,r2 in ((s,S,y,Y),(s*t,S*T,x,X)):
                J=gcd(p,q)
                z,w=r1[0]-r2[0],r1[1]-r2[1]
                assert z*z-d*w*w<0 and (z*z-d*w*w)%(J*J)==0
                pairs+=1;nontrivial+=J>1
print('norm difference tests; common factor',pairs,nontrivial)
assert nontrivial
assert 100*F(47,1000)-4950*F(51,10**6)>4
assert 4*F(1,10**14)+F(1,20000)<F(51,10**6)
print('axis packing margins verified')
