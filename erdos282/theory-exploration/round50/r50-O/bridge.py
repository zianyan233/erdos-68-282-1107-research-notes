# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Small-prime necessary conditions for a single lane switch in a long uncancelled +3 climb."""
from math import isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
def ok(p,v,h):
    # center before jump v, p steps of +3 on each side. Unit denominators throughout.
    a=(h-3*p)%p
    B=set(range(1,p))
    for w in [3]*p+[v]+[3]*p:
        t=(a+w)%p
        if not a:
            B=set(range(1,p)) if (-t)%p in B else set()
        else:
            B={b*(b+t)*pow(a,-1,p)%p for b in B if (b+t)%p}
        a=t
    return bool(B)
for v in [1,-1,-5,-7]:
    density=1
    stats=[]
    for p in range(5,80):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
        count=sum(ok(p,v,h) for h in range(p))
        stats.append((p,count));density*=count/p
    print('jump',v,stats,'remaining',round(density,8))
