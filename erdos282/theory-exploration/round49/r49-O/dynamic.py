# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test the no-3 crossing trigger over two auxiliary moduli, including prime 5 and nonuniform entry times."""
from math import isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for q in (5,17):
    ok={v for v in (-1,1,3) if any((v*x*x-3)%q==0 for x in range(q))}
    assert ok=={3}
    for b in range(3):
        a=b
        for _ in range(2):a=a*(a+1)%3
        assert a==0
for G in (2500,10000,50000):
    lo=2*G;hi=3*G
    ps=[p for p in range(5,G//60) if all(p%d for d in range(2,isqrt(p)+1))]
    groups=[ps[:1],ps[1:12],ps[-10:],ps]
    for primes in groups:
        if not primes:continue
        count=Counter()
        for p in primes:
            q=17 if p==5 else 5
            for t in range(lo+4,hi-1):
                if t%p==0 and t%3==1 and t%q==2:count[t]+=1
        # second moment without an invalid independence estimate on very large p1*p2.
        small=[p for p in primes if p<=isqrt(G)]
        big=[p for p in primes if p>isqrt(G)]
        for t,z in count.items():
            assert sum(t%p==0 for p in big)<=2
        assert count
        C['levels']+=len(count)
        C['incidences']+=sum(count.values())
        C['multiplicity saved']+=sum(count.values())-len(count)
print(C)
