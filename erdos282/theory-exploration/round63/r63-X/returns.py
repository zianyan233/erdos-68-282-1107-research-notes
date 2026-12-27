# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Detect the contribution of the original rational term to the return unit."""
from math import gcd
from collections import Counter
if not __debug__:raise RuntimeError
c=Counter()
for J in (1,2):
    for G in (1,2):
        for t in range(5,1200):
            F=t*J-G;n=t*F-J;m=t*n-F;Z=F*G-J*J
            for p in (7,11,19,23,31,43,47,59,67,71,79,83,103,107,127):
                if n%p or n%(p*p)==0:continue
                h=n//p;r=p*p
                assert gcd(t*m*h,p)==1
                R=(-Z*pow(h*m,-2,r))%r
                assert R==(pow(h,-2,r)-p*t*pow(h*m,-1,r))%r
                assert R!=pow(h,-2,r)
                c[J,G]+=1
print(c)
