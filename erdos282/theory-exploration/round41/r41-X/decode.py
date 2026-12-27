# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Can a prescribed pair of late roots encode two different small markers at an inert prime?"""
from collections import Counter
from math import isqrt
if not __debug__:raise RuntimeError()
C=Counter()
for p in [3,7,11,19,23,31,43,47,59,67,71]:
    assert p%4==3 and all(p%d for d in range(2,isqrt(p)+1))
    R=p*p
    inv={pow(a,-2,R):a for a in range(1,R//2+1) if a%p}
    assert len(inv)==(R-p)//2
    for u in range(1,min(R,77)):
        if u%p==0: continue
        for v in range(1,min(R,80)):
            if v%p==0:continue
            # w=p*a, U=p*u, V=p*v, no other occurrences.
            need=(-pow(u,-2,R)-pow(v,-2,R))%R
            a=inv.get(need)
            if a is None:
                C['empty']+=1
                continue
            assert 2*(p*a)<p**3
            assert ((a*u)**2+(u*v)**2+(a*v)**2)%R==0
            C['decoded']+=1
            if p*a<=p**2//2:C['small']+=1
    # count legal u modulo p given one early marker; v exists iff -1-u^-2 is a nonzero square
    sq={v*v%p for v in range(1,p)}
    assert sum((-1-pow(u,-2,p))%p in sq for u in range(1,p))==(p+1)//2
print(C)
