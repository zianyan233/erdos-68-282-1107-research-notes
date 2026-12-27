# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import gcd
if not __debug__:raise RuntimeError
checked=0
for a in range(2,200):
    for d in (-3,-1,1,3):
        b=a+d
        if b<2 or gcd(a,b)>1:continue
        for u in range(3,16,2):
            if F(a,u*b)>F(1,3)-F(1,10**6):
                assert b<a and u*b<=3*a
                checked+=1
print('admitted near-floor rows',checked)
