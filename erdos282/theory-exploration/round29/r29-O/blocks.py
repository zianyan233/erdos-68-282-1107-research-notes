# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Propagate over one normalized positive constant block between two zeros of the head."""
from math import isqrt
if not __debug__:raise RuntimeError()
unique=[];counts={}
for p in range(3,400,2):
    if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
    S=set(range(1,p))
    for a in range(1,p):
        S={x*(x+a+1)*pow(a,-1,p)%p for x in S}-{0}
    assert p-1 in S
    # count starts, not just final image size
    W={p-1}
    for a in range(p-1,0,-1):
        W={x for x in range(1,p) if x*(x+a+1)*pow(a,-1,p)%p in W}
    assert p-1 in W
    counts[p]=len(W)
    if len(W)==1:unique.append(p)
print('PASS unique normalized starts',unique,'first counts',list(counts.items())[:10])
