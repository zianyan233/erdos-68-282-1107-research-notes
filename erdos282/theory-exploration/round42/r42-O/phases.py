# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""CRT demands that exclude the end of every constant 1 or 3 climb, not arbitrary climbs."""
from itertools import combinations
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for m in (9,12,21,35):
    ps=[41,43,47,53,59,61,67,71,73]
    A=[j for j in range(1,m-2) if j%3==1]
    B=[j for j in range(1,m-2) if j%3==2]
    for p,s in combinations(ps,2):
        lev=set()
        for j in A:
            for k in B:
                x=j+p*((k-j)*pow(p,-1,s)%s)
                x+=p*s*(-x*pow(p*s,-1,3)%3)
                assert x%3==0 and (x-j)%p==0 and (x-k)%s==0
                for v,r in ((1,0),(3,0),(3,1),(3,2)):
                    heads=[x+r-i*v for i in range(m+1)]
                    assert (v==3 and r==0 and all(y%3==0 for y in heads)) or any(y%p==0 or y%s==0 for y in heads[1:])
                    C['landings']+=1
                lev.add(x)
        assert len(lev)==len(A)*len(B)
        C['levels']+=len(lev)
print(C)
