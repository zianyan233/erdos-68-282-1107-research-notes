# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check the polynomial multiplicity argument by direct coefficient arithmetic mod p."""
from collections import Counter
from math import comb
if not __debug__:raise RuntimeError()
C=Counter()
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):r[i+j]=(r[i+j]+v*w)%p
    return r
def D(a):return [i*v%p for i,v in enumerate(a) if i]
def ev(a,x):return sum(v*pow(x,i,p) for i,v in enumerate(a))%p
for p in (13,17,31):
    for cs in ((0,1),(1,2),(2,3,4)):
        f=[1]
        for c in cs:
            if c:f=mul(f,[1,0,c])
        for i,j,c in ((2,1,0),(1,0,1),(3,2,1)):
            e=(p-1)//2
            P=[0]*i+[1]
            W=[0]*(i+j*p)+[1]
            for _ in range(c*e):W=mul(W,f)
            for r in range(7):
                for x in range(p):
                    t=ev(f,x)
                    if pow(t,e,p)==1:
                        assert (ev(W,x)*pow(t,r,p)-pow(x,j,p)*ev(P,x))%p==0
                        C['derivative identities']+=1
                A=mul(f,D(P));B=mul(D(f),P)
                assert len(A)==len(B)
                P=[(a+(e*c-r)*b)%p for a,b in zip(A,B)]
                W=D(W)
for b in range(100,501):
    a=b**3;r=2*b-1
    assert r*(a+b+24*r)<2*a*b
    assert a<(b**5-1)//2
    C['dimension checks']+=1
print(C)
