# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Progression counts, collisions and geometric coverage. Integers only."""
from math import gcd,isqrt
from collections import Counter
if not __debug__: raise RuntimeError()
C=Counter()
for p in (11,13,17,19):
    for d in (8,11,14,17,20):
        if d%p==0:continue
        for v in range(1,46):
            if v%p==0:continue
            s0=d*pow(v,-1,p)%p
            assert (v*s0-d)%p==0
            for ell in (29,31,37,41):
                if p*v%ell==0:continue
                J=[(s0+p*j)%ell for j in range(ell)]
                roots=[next(j for j,s in enumerate(J) if (v*s+c-d)%ell==0)
                       for c in range(-1,d+5)]
                assert roots[d+1]==J.index(0)
                assert len(set(roots))==len(roots)
                # Deleting t leaves a new, distinct prime-test residue.
                assert J.index(0) not in roots[:d+1]+roots[d+2:]
                C['offset tables']+=1
for X,Y in [(7,101),(11,127),(17,257)]:
    p=X
    for d in (8,11,14):
        if d%p==0:continue
        G=X*Y//2
        for Z in (G+X,2*G,3*G,Y*Y//2):
            # Count candidate (s,v) directly, whether or not s is prime, t=vs in window.
            true={(s,v) for s in range(Y,2*Y+1) for v in range(1,Z//s+1)
                  if v*s>=Z-G and (v*s-d)%p==0}
            model=set()
            for v in range(max(1,(Z-G+2*Y-1)//(2*Y)),Z//Y+1):
                if v%p==0:continue
                lo=max(Y,(Z-G+v-1)//v)
                hi=min(2*Y,Z//v)
                first=lo+(d*pow(v,-1,p)-lo)%p
                row=list(range(first,hi+1,p))
                assert max(0,len(row)-1)*p*v<=min(v*Y,G)
                model.update((s,v) for s in row)
            assert true==model
            C['candidates']+=len(true)
            C['windows']+=1
print(C)
