# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from itertools import permutations,combinations_with_replacement
from math import prod,gcd,lcm
from fractions import Fraction as F
from collections import Counter

def six(B,G=1):
    E=[F(i,j) for i in range(1,B+1) for j in range(1,B+1) if gcd(i,j)==1]
    S={(x+y,x*y):(x,y) for x,y in combinations_with_replacement(E,2)}
    for a,b,c,d in combinations_with_replacement(E,4):
        z=(a+b+c+d,1/(G*a*b*c*d))
        if z not in S:continue
        U=(a,b,c,d)+tuple(-v for v in S[z])
        for V in sorted(set(permutations(U))):
            for s in [1,-1]:
                yield tuple(v*s for v in V)
def walk(V,G=1):
    n=len(V);t=F(0);p=F(1);K=[];T=[]
    for i,v in enumerate(V):
        T.append(t);K.append(t/p)
        t+=v;p*=v
        if not t and i<n-1:return
    assert not t and p*G==1
    if not any(t==v for t,v in zip(T,V)):return
    W=[F(0)]*n;mult=F(1)
    for i in reversed(range(1,n)):
        e=1/V[i]
        W[(i+1)%n]-=(G if i==n-1 else 1)*mult/T[i];W[i]+=mult*e/T[i]
        mult*=e-1/T[i]
    assert mult==0
    W[1]+=G;W[0]-=G/V[0]
    d=lcm(*(w.denominator for w in W));W=[int(w*d) for w in W]
    g=gcd(*W)
    if not g or (all(x>=0 for x in W) or all(x<=0 for x in W)):return
    W=tuple(w//g for w in W)
    d=lcm(*(k.denominator for k in K));K=tuple(int(k*d) for k in K)
    return d,K,W
def family(M,odd,G=1):
    d,K,W=M
    if not odd and d%2==0:return
    n=len(K);last=max(i for i,w in enumerate(W) if w)
    if last<2:return
    def floor(x):return x.numerator//x.denominator
    def ceil(x):return -floor(-x)
    A=[1,0]+[None]*(n-2)
    E=[F(G,2**(n-i)) for i in range(n)]
    def rec(i,l,h,z):
        if i==n:
            yield tuple(A),K,l,h
            return
        a,b=A[i-1],K[i-1];u=K[i]
        if i==last:
            c=-sum(a*w for a,w in zip(A[:i],W[:i]))
            if c%W[i]:return
            C=[c//W[i]]
        else:
            C=range(floor(E[i]-max(u*l,u*h))+1,ceil(2*a+max((2*b-u)*l,(2*b-u)*h)))
        for c in C:
            if (c*odd+u*z)%2!=(odd+i)%2:continue
            if gcd(a,b,c,u)!=1:continue
            lo,hi=l,h
            for v,w in ((c-E[i],u),(2*a-c,2*b-u)):
                if w>0:lo=max(lo,F(-v,w))
                if w<0:hi=min(hi,F(-v,w))
                if w==0 and v<=0:break
            else:
                if lo<hi:
                    A[i]=c
                    yield from rec(i+1,lo,hi,z)
    for t in range(d):
        A[1]=t
        for z in ([1] if not odd else [0,1]):
            if (t*odd+d*z)%2!=(1-odd):continue
            yield from rec(2,(E[1]-t)/d,F(2-t,d),z)
