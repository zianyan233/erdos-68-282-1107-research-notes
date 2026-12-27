# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact scheduling check with clipped exponents, reentries and two larger bases in U."""
from math import prod
from itertools import combinations,product
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
P=11**3
def visit(state,U,M,y,f,depth=0):
    W=prod(p**h for p,h in state.items())
    assert f*(M//W)**2<=2**count
    assert (y-2*P*f)**3<=7**3*P
    if W**3*P<=U**6:
        C['stops']+=1
        return
    assert len(state)>=2
    for np in (1,2):
        for pay in combinations(state,np):
            for new in product(*(range(state[p]) for p in pay)):
                dst=state.copy();g=1
                for p,v in zip(pay,new):
                    # Actual order may be higher than the tracked one.
                    old=state[p]+int((p+depth)%5==0)
                    C['above cap']+=int(old>state[p])
                    g*=p**(2*old-v)
                    if v==0:del dst[p]
                    else:dst[p]=v
                p=pay[0];s=min(z for z in state if z!=p)
                C['two > cube root present']+=int(sum(z>11 for z in state)>=2)
                assert not(p>11 and s>11) # otherwise all survivors divide U and we stopped already
                C['rare case']+=int(s>55)
                assert p*s<=25*P and y+3*p*s<=100*P
                assert F(6*p*s,g)**3<=6**3*P
                visit(dst,U,M,2*(y+3*p*s)/g,f*F(2,g),depth+1)
for U,extra in [(13*17,{13:1,17:1}),(67,{67:1}),(5**2,{5:2}),(13,{13:1})]:
    start={7:1,11:1,**extra}
    count=len(start)
    assert 11<U<=25*11**2
    visit(start,U,prod(p**h for p,h in start.items()),F(2*P),F(1))
print(C)
assert all(C[k] for k in ['stops','two > cube root present','rare case','above cap'])
