# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite controls on mass telescoping and exceptional three-adic recurrences."""
from math import gcd,log
from itertools import combinations
if not __debug__:raise RuntimeError
records=0
for D in (5,10,24):
    K=log(6*D)
    slots=[(p,e) for p in (11,13,29,53,101,127,181,241,367,701,5003,6007,20011,100003) for e in range(1,4)]
    for p,r,s in combinations(slots,3):
        z=sorted((log(t)*(e+1)/2,log(t),e) for t,e in (p,r,s))
        if len(set(t for t,e in (p,r,s)))<3:continue
        if any(3*a>b+d+K for (a,b,_),(c,d,_) in zip(z,z[1:])):continue
        assert sum(e*b for a,b,e in z[:-1])<=z[-1][1]+2*K+1e-12
        for (a,b,e),(c,d,f) in zip(z,z[1:]):
            assert c>=2*a-K-1e-12
        records+=1
assert records
print('telescopes',records)
same=removed=checks=0
for x in range(2,35):
    for b in range(2*x+1,1000,2):
        if gcd(x,b)>1:continue
        d=(b//x+1)|1
        g=gcd(x*d-b,b*d);B=b*d//g
        assert gcd(b,d)>0 and g%gcd(b,d)==0
        for p in (3,5,7,11,13,17):
            def power(v):
                z=1
                while v%(p*z)==0:z*=p
                return z
            u,v,w=map(power,(b,d,B))
            assert w<=max(u,v)
            if w>g:assert u!=v and w==max(u,v)
            same+=u==v and u>1
            removed+=w==1 and u>1
            checks+=1
print('valuation rows, equal positive, erased',checks,same,removed)
