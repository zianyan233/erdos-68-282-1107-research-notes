# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Parity test with 2-adic rather than prime shifts and exact elimination."""
from math import gcd,prod,comb
from random import Random
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
rng=Random(3901)
def det(a):
    prev=1;sign=1
    for i in range(len(a)-1):
        if not a[i][i]:
            r=next((j for j in range(i+1,len(a)) if a[j][i]),None)
            if r is None:return 0
            a[i],a[r]=a[r],a[i];sign=-sign
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                v=a[i][i]*a[j][k]-a[j][i]*a[i][k]
                assert v%prev==0
                a[j][k]=v//prev
        prev=a[i][i]
    return sign*a[-1][-1]
def res(f,g):
    m=len(f)-1;d=len(g)-1
    return det([[0]*j+f[::-1]+[0]*(d-1-j) for j in range(d)]+
               [[0]*j+g[::-1]+[0]*(m-1-j) for j in range(m)])
def sub(f,w,h):
    z=[f[-1]]
    for c in f[-2::-1]:
        z=[w*v+h*u for u,v in zip([0]+z,z+[0])]
        z[0]+=c
    return z
def ev(f,t):
    return sum(x*t**i for i,x in enumerate(f))
for i in range(1500):
    m=rng.randrange(1,6);d=rng.randrange(1,6);s=rng.randrange(1,15)
    w=rng.randrange(-50,51);h=2**s*rng.randrange(1,16)
    f=[rng.randrange(-40,41) for _ in range(m)]+[rng.randrange(1,32)]
    if gcd(*f)>1:continue
    P=[rng.randrange(-42,43) for _ in range(d)]+[2*rng.randrange(-16,16)+1]
    G=sub(f,w,h);R=res(G,P)
    assert (R-(-1)**(m*d)*G[0]**d*P[-1]**m)%2**s==0
    assert h**m%gcd(*G)==0
    if G[0]%2**((s+d-1)//d)==0:
        C['excluded']+=1
        continue
    if G[0]%2==0:C['even retained']+=1
    C['retained']+=1
    assert R
    for j in range(-12,13):
        assert (ev(f,w+j*h)-G[0])%2**s==0
        v=gcd(ev(f,w+j*h),ev(P,j))
        assert v and R%v==0
        C['value tests']+=1
        C['nonunit']+=int(v>1)
# Essential oddness: f(x)=x+1, w=0, h=8, P(z)=8z+1
assert res([1,8],[1,8])==0
# The congruence can fail after replacing d with the wrong power threshold.
assert 2**3%8==0 and 2%8!=0
for m in range(1,6):
    for D in range(2,150):
        f=[rng.randrange(-10,11) for _ in range(m)]+[1]
        roots=[j for j in range(-150,151) if ev(f,j)%D==0]
        for start in range(len(roots)-m):
            v=roots[start:start+m+1]
            assert prod(x-y for i,x in enumerate(v) for y in v[:i])%D==0
            assert (v[-1]-v[0])**comb(m+1,2)>=D
            C['Vandermonde windows']+=1
print(C)
