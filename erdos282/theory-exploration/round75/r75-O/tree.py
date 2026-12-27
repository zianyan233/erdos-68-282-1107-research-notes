# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import isqrt
if not __debug__:raise RuntimeError
primes=[p for p in range(101,2500) if all(p%l for l in range(2,isqrt(p)+1))]
stats=[[] for _ in range(41)]
for p in primes:
    root={t*t%p:t for t in range(p)}
    T={1,p-1}
    for l in range(2,41):
        A=set()
        for y in T:
            discr=((l-1)**2-4*l*(l-2-(l-1)*y))%p
            if discr not in root:continue
            for sign in (-1,1):
                A.add((l-1+sign*root[discr])*pow(2*l,-1,p)%p)
        assert {1,-pow(l,-1,p)%p}<=A
        T=A;stats[l].append(len(T))
for j in (2,3,4,5,10,20,30,40):
    v=stats[j]
    print(j,len(v),sum(v),max(v),sum(x==2 for x in v),round(sum(2.**(-x) for x in v)/len(v),5))
