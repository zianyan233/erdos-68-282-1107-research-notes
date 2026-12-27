# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Build exact clipped initial intervals without using the claimed residue estimates."""
from fractions import Fraction as F
from math import isqrt,gcd
from collections import Counter
from bisect import bisect_left
if not __debug__:raise RuntimeError()
C=Counter()
def children(t):
    # t is the actual upper endpoint of the residual interval.
    first=isqrt(t.denominator//t.numerator)+1
    total=F()
    weights=[]
    for n in range(first,first+75):
        hi=min(t,F(1,(n-1)**2))
        w=hi-F(1,n*n)
        assert w>0
        if n==first and hi<F(1,(n-1)**2):C['clipped']+=1
        weights.append(w/t);total+=w
    tail=F(1,(first+74)**2)
    assert total+tail==t
    assert all(x>=y for x,y in zip(weights[1:],weights[2:]))
    assert max(weights)<=F(4,first)
    for m in [2,4,7,11,13]:
        sums=[sum(weights[i::m]) for i in range(m)]
        assert max(sums)-min(sums)<=2*max(weights)
        C['residue tests']+=1
    return first,weights[0]*t
def partition(P):
    # Work inside [0,16/25), a strict subwindow.
    states=[(F(),F(16,25),())]
    for n in range(2,P):
        after=[]
        for x,t,w in states:
            v=F(1,n*n)
            after.append((x,min(v,t),w))
            if t>v:after.append((x+v,t-v,(*w,n)))
        states=after
    states.sort()
    assert sum(t for _,t,_ in states)==F(16,25)
    assert all(x+t==z for (x,t,_),(z,_,_) in zip(states,states[1:]))
    for x,t,w in states:
        if all(n in w for n in range(5,P//2+1)):continue
        assert t<=F(1,(P-1)**2)
        C['prefixes']+=1
        C['last taken']+=int(P-1 in w)
        for j in range(2):
            n,t=children(t)
            assert n>=P
    starts=[x for x,_,_ in states]
    for q in (60,101,132,289):
        for a in range(1,(16*q+24)//25):
            if gcd(a,q)!=1:continue
            s=F(a,q);i=bisect_left(starts,s)
            if i==len(states) or starts[i]>s:i-=1
            x,t,w=states[i]
            assert x<=s<x+t
            for n in range(2,P):
                assert (s>=F(1,n*n))==(n in w)
                if n in w:s-=F(1,n*n)
            assert s==F(a,q)-x
            C['grid']+=1
for p in (11,14,17):partition(p)
assert C['last taken'] and C['clipped']
print(C)
