# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact truncated local experiment: random reciprocal squares and true order losses.
State x records p^2 times a sum modulo p. Kill the path at a root divisible by p^2.
"""
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
def trial(p):
    step=Counter(pow(n,-2,p) for n in range(1,p))
    a=[0]*p;a[0]=1
    # Conditional on exactly p unit hits of height one.
    for _ in range(p):
        c=[0]*p
        for i in range(1,p):
            for s,w in step.items():c[(i+s)%p]+=w*a[i]
        if not sum(a[1:]):
            assert sum(a)==1
            for s,w in step.items():c[s]=w
        a=c
    fail=F(sum(a[1:]),(p-1)**p)
    # Exact number of order-one hits among p^2 roots has conditional mean p^2/(p+1).
    alive=F(p*p-1,p*p)**(p*p)
    print(p,'prob no higher order',round(float(alive),5),'zero within p hits',round(float(1-fail),5))
for p in (3,5,7,11,13,17,19,23,31,43,67,101):
    trial(p)
