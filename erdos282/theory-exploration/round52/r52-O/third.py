# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Direct finite field comparison with and without the left row at y+v."""
from math import isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for p in range(5,54):
    if any(p%j==0 for j in range(2,isqrt(p)+1)):continue
    Q={x*x%p for x in range(1,p)}
    for d in range(1,p):
        for v in (1,3):
            h=(d-v)%p
            A=(v*v-4*h*v)%p;B=(v*v+4*h*v)%p
            if not h or not A*B or (A in Q)==(B in Q):continue
            T=A if A in Q else B
            for e in range(1,p):
                l=(h+e)%p
                if not l:continue
                D=[(h*h+2*l*(v+u))%p for u in range(p) if u*u%p==T]
                M=((h*h+2*l*v)**2-4*l*l*T)%p
                assert D[0]*D[1]%p==M
                if not M:continue
                possible=False
                for b in range(1,p):
                    bx=b*(b+h)*pow(l,-1,p)%p
                    by=bx*(bx-v)*pow(h,-1,p)%p
                    if by*by%p==v*v%p:possible=True;break
                assert possible==any(z in Q for z in D)
                C['A' if T==A else 'B',possible]+=1
print(C)
assert len(C)==4
