# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite local certificates for simultaneous first and second losses."""
from itertools import combinations
from math import prod,isqrt
if not __debug__:raise RuntimeError()
def kernel(x):
    a=2
    while a*a<=abs(x):
        while x%(a*a)==0:x//=a*a
        a+=1
    return x
def cases(r):
    L=[-i*(3*i+4) for i in range(1,r)]
    return {kernel(prod(S)) for k in range(r) for S in combinations(L,k)}
def sieve(r,m,cs):
    sq={a*a%m for a in range(m)}
    out=set()
    for w in range(m):
        t=3+21*w*w
        if (4*t-3)%m not in sq or (1+14*w*w)%m not in sq:continue
        A=r*(r+4)-4*t;B=r*(4*t-3*r)
        for c in cs:
            if (c*B*(A if c<0 else 1))%m in sq:out.add(c)
    return out
for r in (5,6):
    cs=cases(r);sizes=[len(cs)]
    for m in (256,243,125,343):
        cs=sieve(r,m,cs)
        sizes.append(len(cs))
    print('r',r,'remaining classes',sizes)
    assert not cs
# Full sign weights by enumerating all square subproducts for exceptional d.
def units(L):
    if 0 in L:return 0
    count=0
    for n in range(len(L)+1):
        for S in combinations(L,n):
            x=prod(S)
            if x>0 and isqrt(x)**2==x:
                if n%2:return 0
                count+=1
    return count*512//2**len(L)
def shifts(d,v):
    for r in range(1,10):
        A=v*(r*(r+4)*v-4*d);B=r*v*(4*d-3*r*v)
        yield 0 if d==r*v else units([-i*(3*i+4) for i in range(1,r)]+[A,B])
for v in (1,3):
    low=[]
    for d in [v-4,*range(1,1001,2)]:
        W=list(shifts(d,v))
        if sum(W)<64:low.append((d,W))
    assert low==[(3*v,[0,0,0,0,8,8,4,2,0])]
    print(v,'below 1/8',low)
