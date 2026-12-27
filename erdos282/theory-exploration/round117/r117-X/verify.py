# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import gcd
tests = 0
for u in range(2,50):
    for v in range(1,u):
        if gcd(u,v)>1: continue
        x=F(u,v)
        y=2*x*x-1
        assert (2*y).denominator == (2*x).denominator**2
        for h in [F(1,4),F(5,3),F(2),F(17)]:
            n=h*x
            m=n*x
            R=1/(h*h*(x*x-1))
            assert R-1/n**2 == 1/((h/2)**2*(y*y-1))
            assert R-1/n**2-1/m**2 == 1/((n/2)**2*(y*y-1))
            if h>=2:
                assert (m-1)**2*(R-1/n**2)>=1
            tests+=1
print('identities and reset gate:', tests)

