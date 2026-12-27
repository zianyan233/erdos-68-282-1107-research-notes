# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Use exact integer inequalities. Exhaust the exceptional range at w=1 and
compare inverse formulas with direct sweeps over short rational input grids."""
from math import gcd,isqrt
from collections import Counter
if not __debug__: raise RuntimeError
def roots(a,q):
    n=isqrt((q-1)//a)+1
    u=a*n*n-q
    if n<5 or not u:return
    m=isqrt((q*n*n-1)//u)+1
    if m>n:return n,m
def recover(t,w,X,Y):
    p=t*X-Y
    n0=t*p-w*w*X
    m0=t*n0-w*w*p
    assert (m0%w**5==0)==((Y-(t-w*w*pow(t,-1,w**5)-w**4*pow(t,-3,w**5))*X)%w**5==0)
    if m0%w**5:return
    assert n0%w**4==0 and p%w**2==0
    n=n0//w**4;m=m0//w**5
    if n<5 or m<=n or roots(t,w*n*m)!=(n,m):return
    g=gcd(t,n*m)
    assert g==gcd(t,X*Y)
    assert (t*n*m-w*(n*n+m*m))*w**5==p*Y-w*w*X*X
    return t//g,w*n*m//g,n,m
expected={(j,g,t) for (j,g,h) in [(1,1,3),(1,2,4),(2,1,3),(2,2,3)] for t in range(h,200)}
expected.add((2,3,3))
found={(j,g,t) for j in range(1,7) for g in range(1,100) for t in range(1,200) if recover(t,1,j,g)}
assert found==expected
print('unit below 200',len(found),recover(3,1,2,3))
seen=Counter()
for q in range(17,1701):
    for a in range(1,(q+15)//16):
        if gcd(a,q)>1:continue
        R=roots(a,q)
        if R is None:continue
        n,m=R;d=gcd(q,n*m);w=q//d;t=a*n*m//d
        Z=t*n*m-w*(n*n+m*m)
        F=(w*n*n+Z)//m
        X=(F*F+w*Z)//n
        Y=(X*X+w**3*Z)//F
        assert 0<X<7*w*w and 0<Y<100*w**3
        assert recover(t,w,X,Y)==(a,q,n,m)
        seen['all']+=1
        if not Z:seen['exact two']+=1
        if X>2*w*w or Y>2*w**3:seen['small t']+=1;assert t<200*w**4
print('direct',seen)
for w in range(1,9):
    H=w**5
    inv={}
    for t in range(H):
        if gcd(t,w)>1:continue
        s=((t**3-2*w*w*t)*pow(t*t-w*w,-1,H))%H
        assert s not in inv and gcd(s,w)==1
        inv[s]=t
    for X in [1,2*w**2,w**2]:
        for Y in [1,w**3,2*w**3]:
            d=gcd(X,H)
            if gcd(Y,H)!=d:continue
            t=next(t for s,t in inv.items() if (s*X-Y)%H==0)
            t+=((200*w**4+H-t-1)//H)*H
            assert recover(t,w,X,Y)
    print('w, unit permutation size',w,len(inv))
