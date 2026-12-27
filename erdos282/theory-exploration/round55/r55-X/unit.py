# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""In a finite splitting field model over a prime, enumerate all signs and recover an input."""
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for p in (53,73,97):
    S={}
    for x in range(p):S.setdefault(x*x%p,[]).append(x)
    for a,u,d in product(range(1,6),repeat=3):
        roots=[t for t in range(p) if (t**4-a*u*t*t+a**3*d)%p==0]
        if len(roots)!=4:continue
        b,c,e=roots[:3];C['quartics']+=1
        seen={}
        for n in range(p):
            for x,y,z in product(*(S.get((a*n-i)%p,()) for i in (b,c,e))):
                r=(x-y)*pow(x-z,-1,p)%p
                assert r not in (0,1)
                # c-b = r(x-z)(2x-r(x-z)), e-b = (x-z)(2x-(x-z))
                g=((c-b)*pow(r,-1,p)-(e-b))*pow(1-r,-1,p)%p
                assert g==(x-z)**2%p and g
                out=((e-b+g)**2*pow(4*g,-1,p)+b)*pow(a,-1,p)%p
                assert out==n and seen.setdefault(r,n)==n
                C['recoveries']+=1
print(C)
assert C['recoveries']>1000
