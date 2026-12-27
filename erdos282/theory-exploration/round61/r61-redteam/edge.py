# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""All one-exception words in small gaps incl. boundary, and a direct denominator probe."""
from collections import Counter
if not __debug__:raise RuntimeError
c=Counter()
for d in range(4,160):
    l=d%3
    if not l:continue
    for j in range(l,d,3):
        for k in range(d-l,0,-3):
            v=k-j
            if v>1 or v%2==0 or v%3==0:continue
            if (d+j)%3==0 or (d+k)%3==0:continue
            c['single']+=1
            if v<0:
                assert k+3<d and k+3!=j
                c['negative']+=1
for p in (7,11,13,17,19,23,29,31,37):
    for v in range(1,62,2):
        if v%3==0:continue
        # Start at B=v-3 with arbitrary denominator. Demand +3 and +3 after landing.
        for g in range(p):
            b=((v-3)*g+3)%p
            b1=b*g%p
            h=b1*pow(-3,-1,p)%p
            if (b1*h+3)%p:continue
            assert (h*h-1)%p==0
            assert any(((2*(v-3)*g+3)**2-D)%p==0 for D in (45-12*v,12*v-27))
            c['local']+=1
print(c)
