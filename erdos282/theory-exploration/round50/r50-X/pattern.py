# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test local surjectivity of a three-root, two-auxiliary-prime correction modulo odd primes."""
from math import isqrt
if not __debug__:raise RuntimeError()
for k in (2,3):
    bad=[]
    for p in range(3,600,2):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
        Q={x*x%p for x in range(1,p)}
        possible={(x+pow(x,k,p)+y)%p for x in Q for y in Q}
        missing=set(range(p))-possible
        if missing:bad.append((p,len(missing),sorted(missing)[:3]))
    print('power',k,'fail count',len(bad),'first',bad[:12])
