# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Critical values computed from normalized rows, indexed by target."""
from fractions import Fraction as F
if not __debug__: raise RuntimeError("assertions required")
words=((8,11,16,13,16,11,8,13),(19,20,29,20,19,34,25,34),(16,19,32,29,26,23,34,29),(23,24,25,36,23,30,37,30),(24,35,36,37,40,27,32,37))
for j,A in enumerate(words):
    c=[F(a,b) for a,b in zip(A,A[1:]+A[:1])]
    ages=[[1/(4*r) for r in c[-1:]+c[:-1]]]
    for _ in range(5):
        prev=ages[-1]
        ages.append([prev[i-1]*(1-c[i-1]*prev[i-1]) for i in range(8)])
    assert min(map(min,ages))>0
    assert max(ages[1])*2*max(c)<1
    assert max(ages[5])<min(ages[0]+ages[1])
    assert all(len(set(col))==6 for col in zip(*ages))
    print("word",j,"upper 2, lower 1..2, upper 6:",max(ages[1]),min(ages[0]+ages[1]),max(ages[5]))
print("PASS: 40 targets, 600 same-target comparisons, contraction and separation after age two")
