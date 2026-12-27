# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd
if not __debug__:raise RuntimeError
for f in (-1,1):
    K=243*(6*f+1)**2
    poss=set()
    for u in range(1,27,2):
        for g in range(1,u*u+1,2):
            if u*u%g or g%gcd(u,3) or K%g or g%9 or g%27==0:continue
            if u%9==0 or u%3:continue
            poss.add((u,g,K//g))
    print(f,K,sorted(poss))
