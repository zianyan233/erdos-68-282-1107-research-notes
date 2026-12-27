# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd,isqrt,lcm
from itertools import combinations
if not __debug__:raise RuntimeError
rows=0;heavy=0
for W in (42,60,210,324,1024,2310,30030):
    for V in range(2,400):
        cut={}
        for q in range(1,19):
            m=1+isqrt(((q*W)**2-1)//V)
            g=gcd(q*W,m)
            cut[q]=(m,g)
        for q,r in combinations(cut,2):
            m,g=cut[q];n,h=cut[r]
            d=abs(r*m-q*n)
            if d==0:continue
            assert d<r and d%gcd(g,h)==0
            assert g//gcd(g,W)<=q
            rows+=1;heavy+=V>W
print('unequal directions, large lift',rows,heavy)
