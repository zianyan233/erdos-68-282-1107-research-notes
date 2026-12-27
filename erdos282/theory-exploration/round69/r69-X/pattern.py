# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Ideal interval cover for an adjacent match. At ratio 3:2 use
u_j/u_{j+1} instead of u_j^3/u_{j+1}^2, avoiding exact equality."""
from fractions import Fraction as F
from itertools import product
if not __debug__:raise RuntimeError
r=F(3,2)
for i in range(1,11):
    cost=F(1,2)*r**(-i)
    cover=F(1,2)+F(3,4)-F(1,2)*(r-1)
    assert cover==1 and 1-cost<cover
    print(i,'missing capacity',cost)
# A return at distance 2 (no match) does not give the same cover.
assert F(1,2)+r*r/2-F(1,8)<1+r/2
