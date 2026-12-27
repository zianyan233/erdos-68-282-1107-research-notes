# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Local no-solution sets for the three-step pattern, by actual forward rows."""
from math import isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for p in range(5,74):
    if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
    Q={b*b%p for b in range(1,p)}
    for d in range(1,p):
        for e in range(1,p):
            if not (d+e)%p:continue
            # height d+e to d to 0 then v. b must hit -v at zero.
            outcomes=set()
            for b in range(1,p):
                bx=b*(b+d)*pow(d+e,-1,p)%p
                if bx:outcomes.add(-bx*bx*pow(d,-1,p)%p)
            for v in (1,3):
                c=-d*v%p
                M=(d**4+16*d*v*(d+e)**2)%p
                if not M:continue
                R=[z for z in range(1,p) if z*z%p==c]
                D=[(d*d+4*(d+e)*z)%p for z in R]
                assert (v in outcomes)==any(i in Q for i in D)
                if not R:
                    C['base']+=1;continue
                assert len(D)==2 and D[0]*D[1]%p==M
                if M in Q:
                    assert (D[0] in Q)==(D[1] in Q)
                    C['split' if v in outcomes else 'extra veto']+=1
                else:
                    C['mixed']+=1
                    assert v in outcomes
assert min(C.values())>0 and len(C)==4
print('tested',sum(C.values()),C)
