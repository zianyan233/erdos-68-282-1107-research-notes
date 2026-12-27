# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Enumerate finite field states avoiding a denominator prime on constant rises."""
def core(p,v):
    S={(a,b) for a in range(p) for b in range(1,p)}
    steps=0
    while S:
        T=set()
        for a,b in S:
            for d in range(1,p):
                if (a*d-b-a-v)%p==0 and ((a+v)%p,b*d%p) in S:
                    T.add((a,b));break
        steps+=1
        if S==T:return 'survives',len(T),steps
        S=T
    return 'empty',steps
for p in [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]:
    print(p,core(p,1),core(p,3))
