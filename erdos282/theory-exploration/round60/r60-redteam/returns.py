# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Enumerate a superset of the permitted odd descents, and replay the
individual prime conditions by propagating arbitrary input denominators."""
from math import isqrt
from collections import Counter
from functools import lru_cache
if not __debug__:raise RuntimeError()
@lru_cache(None)
def ker(z):
    h=max(i for i in range(1,isqrt(abs(z))+1) if z%(i*i)==0)
    return z//(h*h)
c=Counter()
def check(path):
    for cap in (2,3,5,22):
        for pos in (1,3):
            if not path and pos==3:continue
            x=22;last=3;cert=[]
            for v in path+(pos,):
                if ker(last)!=ker(v):
                    if cert:
                        j,prev,cl=cert[-1]
                        assert j>x and cl==ker(last)<0 and (j-x)%cl==0
                    cert.append((x,ker(last),ker(v)))
                    if len(cert)==cap:break
                x+=v;last=v
            assert cert and (cert[-1][-1]>0 or len(cert)==cap)
            c[cap]+=1
    for u in range(1,22+sum(path),2):check(path+(-u,))
check(())
print('descent certificates by cap',sorted(c.items()))
primes=[p for p in range(7,152) if all(p%i for i in range(2,isqrt(p)+1))]
hits=Counter()
for p in primes:
    for C in (0,1,-2):
        heights=[C+i for i in (-9,-6,-3,0,-1,2,5)]
        def walk(b,i,choices):
            if i==6:
                s,r,f,g,h,_=choices
                assert (r*(C-6)-(C-9)*s*s+(C-6)*s-C+3)%p==0
                if C==0:assert (3*(2*r*r-r)**2+1)%p==0
                if C==1:assert (2*f-5*r*r+2*r+1)%p==0 and ((2*f*f+f)**2+3)%p==0
                if C==-2:
                    assert (h*h-1)%p==0 and (2*g*g-3*g-3*h)%p==0
                    assert any((a*a-D)%p==0 for a in range(p) for D in (33,-15))
                hits[C]+=1
                return
            x,y=heights[i:i+2]
            if x%p:opts=[(b+y)*pow(x,-1,p)%p]
            elif (b+y)%p:return
            else:opts=range(p)
            for z in opts:walk(b*z%p,i+1,choices+[z])
        for b in range(p):walk(b,0,[])
assert all(hits[C] for C in (0,1,-2))
print('full local paths, including nonunits',hits)
