# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Rational necessary region after the last prime. Only a relaxation, not a trajectory search."""
from fractions import Fraction as F
if not __debug__:raise RuntimeError()
eta=F(219,1000);rho=F(999,1000)
assert eta<F(1,1)/F(91,20)
assert 5*eta*rho>1 and 2/eta<10
lo=3*eta/2
hi=1/(5*rho*rho*eta)
print('if first cofactor 3 and g=3: c between',lo,hi)
for c in [F(1),F(19,20),F(9,10),F(3,4),F(1,2),F(1,3)]:
    options=[]
    for u1 in range(3,21,2):
        # p -> u1*r, no ratio smaller than rho*c
        top=min(c,1/(rho*u1))
        if u1%3==0:top2=min(top,2*top/3)
        else:top2=top
        if top2<=eta:continue
        for u2 in range(3,51,2):
            # u1*r -> u2*s; true ratio is bounded by u1^2/g1
            g1=3 if u1%3==0 else 1
            if u2*rho*c*eta>=u1*u1*top/g1:continue
            if u2%3==0 and 2*top2/3<=eta:continue
            options.append((u1,u2))
    print('c',c,'relaxed options',options)
