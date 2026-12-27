# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact orthogonality counts for inverses, with a separate floating character check."""
from collections import Counter
from cmath import exp,pi
if not __debug__:raise RuntimeError()
for p in [3,5,7,11,13,17,19,23,29,31,41]:
    pairs=Counter(((x+y)%p,(pow(x,-1,p)+pow(y,-1,p))%p)
                  for x in range(1,p) for y in range(1,p))
    E=sum(v*v for v in pairs.values())
    assert E<=3*p*p and all(v<=2 for (s,t),v in pairs.items() if s)
    roots=[exp(2j*pi*t/p) for t in range(p)]
    M=[]
    for b in range(p):
        V=[abs(sum(roots[(a*x+b*pow(x,-1,p))%p] for x in range(1,p)))**4 for a in range(p)]
        M.append(round(sum(V)))
        if b:assert max(V)<=3*p**4/(p-1)+1e-5
    assert sum(M)==E*p*p and len(set(M[1:]))==1
    print(p,E,M[1])
