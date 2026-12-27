# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check initial-height telescoping, simultaneous partial losses, low-weight tail."""
from itertools import combinations
from math import log,prod
if not __debug__:raise RuntimeError
pays=multi=0
for power in range(1,4):
    for P in combinations((5,7,11,13,17,19,23,29),4):
        y=prod(P)**(power+1)
        for n in (1,2,3,4):
            F=prod(P[:n])**power
            g=prod(P[:n])**(power+1)
            a=y+3*P[0]*P[1]-1
            z=(2*a-1)//g
            assert z*F<y and 5*F<=g
            pays+=1;multi+=n>1
print('event bounds, multiple',pays,multi)
ok=0
for D in (1,5,10):
    K=log(6*D)
    for P in combinations((5,7,11,13,23,29,53,103,521,1213,20011,100003),4):
        for E in ((1,1,1,1),(2,1,1,1),(1,2,1,1),(1,1,2,1),(1,1,1,2)):
            rows=sorted(((e+1)*log(p)/2,log(p),e) for p,e in zip(P,E))
            if any(3*x[0]>x[1]+y[1]+K for x,y in combinations(rows,2)):continue
            large=[r for r in rows if r[0]>K+1]
            if not large:continue
            assert sum(l*e for w,l,e in large)<=2*large[-1][0]+K*(len(large)-1)+1e-10
            ok+=1
assert ok
print('admissible tails',ok)
