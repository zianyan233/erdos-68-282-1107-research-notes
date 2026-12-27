# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Attack the moving discriminant, step clearing, square case and source split."""
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError
def step(a,b):
    d=(b//a+1)|1
    r=a*d-b
    g=gcd(r,b*d)
    return r//g,b*d//g,d,g
def part(n,p):
    v=1
    while n%p==0:v*=p;n//=p
    return v
rows=Counter()
for a in range(2,90):
    for b in range(2*a+1,3000,2):
        if gcd(a,b)!=1:continue
        m,n,x,g=step(a,b)
        if m<2:continue
        h,z,d,G=step(m,n)
        if h<2:continue
        A,B,C=a,g*m,g*G*h
        delta=B*B-4*A*C
        assert gcd(delta,a)==1 and delta
        assert A*x*x-B*x+C==B*d
        W=B*(d//part(d,3))
        assert (2*A*x-B)**2-delta==4*A*W*part(d,3)
        rows['strict']+=1
        rows['negative' if delta<0 else 'positive']+=1
        if delta>0 and isqrt(delta)**2==delta:
            rows['split']+=1
            y=isqrt(delta)
            assert min(abs(2*A*x-B+s*y) for s in (-1,1))<=8*A*W*y
        if part(d,3)>G:
            assert G%part(n,3)==0
            rows['large3']+=1
        for p in (3,5,7,11,13):
            u,v,w=map(lambda r:part(r,p),(n,d,z))
            assert G%min(u,v)==0 and w<=max(u,v)
            if u!=v:assert w==max(u,v)
            if u==v and v>1:rows['tie']+=1
assert min(rows[k] for k in ('positive','negative','split','large3','tie'))>0
print(dict(rows))
