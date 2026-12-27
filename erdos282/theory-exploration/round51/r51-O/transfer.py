# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""One-sided vs two-sided switch obstruction over a prime. Positive tests are necessary, not sufficient."""
from math import isqrt
if not __debug__:raise RuntimeError()
def counts(p,w):
    # reachable denominators at h after the preceding multiple of p;
    # good denominators at h that can reach the next required b=-3.
    pre={0:{-3%p}};post={0:{-3%p}};units=set(range(1,p))
    def step(a,b):return b*(b+a+3)*pow(a,-1,p)%p
    for i in range(1,p):
        h=3*i%p
        pre[h]=units if i==1 else {step(h-3,b) for b in pre[(h-3)%p]}&units
        k=-h%p
        post[k]={b for b in units if step(k,b) in post[(k+3)%p]}
    A=B=0
    for h in range(p):
        t=(h+w)%p
        def can(S):
            if h==0:return -t%p in S
            return any(b*(b+t)*pow(h,-1,p)%p in post[t] for b in S)
        A+=can(units)
        B+=can(pre[h] if h else units)
    return p-A,p-B
for p in range(5,102):
    if any(p%j==0 for j in range(2,isqrt(p)+1)):continue
    C=[counts(p,w) for w in range(p) if w!=3]
    assert all(a<=b for a,b in C)
    print(p,'minimum excluded',min(a for a,b in C),min(b for a,b in C),'average',tuple(round(sum(t)/len(t),2) for t in zip(*C)))
