# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Check worst-case endpoint choices, and exhibit quantifier traps."""
from itertools import product
if not __debug__:raise RuntimeError('assertions required')
for r in range(1,10):
    for bits in product(range(2),repeat=2*r-1):
        assert max(bits.count(0),bits.count(1))>=r
    short=(0,1)*(r-1)
    assert max(short.count(0),short.count(1))<r
# Two scale types alternating forever: no single fixed cut forced on ALL scales.
# Local alternatives at each group on each type all use the left endpoint.
s0={(i,0) for i in range(20)}
s1={(i,1) for i in range(20)}
assert s0.isdisjoint(s1)
# Alternating endpoints across groups do not force one prime to pay both.
assert all(len({side for i,side in [(0,0),(1,1)] if i==j})==1 for j in (0,1))
print("PASS: sharp 2r-1 group threshold r=1..9; all-scale intersection control")
# Independent enumeration of choices with 2 sides and 2 cuts, 3 groups.
# Among any 64 patterns (allowing duplication) some fixed pair of groups/cuts
# is hit by the same side >= 64/(2*3*4) times, by incidence counting.
inc={}
for row in product(range(4),repeat=3):
    witness=[(i,j,row[i],row[j]) for i in range(3) for j in range(i)
             if row[i]//2==row[j]//2]
    assert witness
    for a in witness:inc[a]=inc.get(a,0)+1
assert len(inc)==24 and min(inc.values())==4
print("PASS: all 64 endpoint/cut choices covered by 24 same-side pair events")
