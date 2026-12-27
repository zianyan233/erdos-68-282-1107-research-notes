# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from itertools import combinations,product
from fractions import Fraction as F
def walks(n):
    assert n%4==0
    for u in combinations(range(1,n-1),n//2-1):
        t=0;s=1;K=[]
        for i in range(n):
            K.append(t*s)
            e=1 if i==0 or i in u else -1
            t+=e;s*=e
            if not t and i<n-1:break
        else:
            assert t==0 and s==1
            yield tuple(K)
            yield tuple(y*(-1 if j%2==0 else 1) for j,y in enumerate(K))
def weights(K):
    n=len(K);t=[abs(q)*(1 if K[2]>0 else -1)*(-1) for q in K]+[0]
    # T_{i+1}=T_i-e_i; derivative h_{i+1}=(e_i+1/T_i)h_i+(l_{i+1}-e_i l_i)/T_i
    W=[F(0)]*n;mult=F(1)
    for i in reversed(range(1,n)):
        e=t[i]-t[i+1]
        W[(i+1)%n]+=mult/t[i]; W[i]-=mult*e/t[i]
        mult*=F(e)+F(1,t[i])
    assert not mult
    W[1]+=1;W[0]+=t[1]
    from math import lcm,gcd
    d=lcm(*(w.denominator for w in W));W=[int(w*d) for w in W]
    g=gcd(*W)
    return tuple(w//g for w in W)
def patterns(K,odd=True):
    n=len(K);W=weights(K)
    last=max(i for i,w in enumerate(W) if w)
    A=[1,0]+[None]*(n-2)
    err=8
    def rec(i,l,h):
        if i==n:
            yield tuple(A),l,h
            return
        a,b=A[i-1],K[i-1];d=K[i]
        if i==last:
            c=-sum(a*w for a,w in zip(A[:i],W[:i]))
            if c%W[i]:return
            C=[c//W[i]]
        else:
            def floor(x):return x.numerator//x.denominator
            def ceil(x):return -floor(-x)
            C=range(floor(F(1,2**(n-i))-max(d*l,d*h))+1,ceil(2*a+max((2*b-d)*l,(2*b-d)*h)))
        for c in C:
            if odd and c%2==i%2:continue
            lo,hi=l,h
            for u,v in ((c-F(1,2**(n-i)),d),(2*a-c,2*b-d)):
                if v>0:lo=max(lo,F(-u,v))
                if v<0:hi=min(hi,F(-u,v))
                if v==0 and u<=0:break
            else:
                if lo<hi:
                    A[i]=c
                    yield from rec(i+1,lo,hi)
    yield from rec(2,F(1,2**(n-1)),F(2))
