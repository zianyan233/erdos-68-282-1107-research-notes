# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite stress test for keeping the endpoint label and actual cut together."""
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError("assertions required")
def check(rows):
    n=len(rows)
    cuts=[[],[]]
    for i in range(len(rows[0])):
        counts=Counter(r[i] for r in rows)
        a=max(counts,key=counts.get)
        rows=[r for r in rows if r[i]==a]
        assert len(rows)*4**(i+1)>=n
        side=a//2
        cuts[side].append((i,a%2))
        assert all(all(row[j]==2*side+c for j,c in cuts[side]) for row in rows)
        assert max(map(len,cuts))*2>=i+1
    return len(rows)
# All patterns; no independence or uniformity assumption in the argument.
rows=list(product(range(4),repeat=7))
assert check(rows)==1
assert check(rows[::13]+rows[::37]*3)>=1
print("PASS: prefix survives on 16384 patterns and uneven multiplicities")
# Test multiplicity bound for toy shifted linear forms, not prime counts.
for h in range(2,12):
    forms=[(n,n+j) for n in range(60) for j in range(1,h+1)]
    assert max(Counter(x for n,x in forms).values())==h
print("PASS: form-index collision bound, toy sizes 2..11")
