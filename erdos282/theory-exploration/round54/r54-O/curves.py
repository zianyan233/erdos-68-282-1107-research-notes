# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Direct parameter counts and polynomial fiber check, including deleted line."""
from collections import Counter
from itertools import combinations
if not __debug__:raise RuntimeError()
cnt=Counter()
for p in (53,67,97,131):
    squares={x*x%p for x in range(p)}
    for e in (0,1):
        for m in (1,2,-1,-2):
            sets=[]
            for d in ((5,8,11) if m>0 else (4,7,10)):
                k=-d if m>0 else d
                for j in (1,d//2,d-1):
                    c=j-d*(1-e if m>0 else e)
                    points=set()
                    for delta in range(1,p):
                        for v in range(p):
                            P=(delta*v+1-2*e)*pow(m,-1,p)%p
                            Q=(2*P+delta)%p
                            if (Q*(P+k*v)+c)%p==0:points.add((P,Q))
                    fibers=set()
                    for P in range(p):
                        b=-2*P*P+k*m*P+c+k*(2*e-1)
                        disc=(b*b+8*c*P*P)%p
                        roots=[Q for Q in range(p) if (P*Q*Q+b*Q-2*c*P)%p==0]
                        if P:assert len(roots)==(1 if not disc else 2 if disc in squares else 0)
                        fibers.update((P,Q) for Q in roots if (Q-2*P)%p)
                    assert points==fibers and (abs(len(fibers)-p)-3)**2<=16*p
                    sets.append(points);cnt['curves']+=1
            for a,b in combinations(sets,2):
                assert len(a&b)<=9
                cnt['intersections']+=1
print(cnt)
