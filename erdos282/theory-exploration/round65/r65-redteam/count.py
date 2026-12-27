# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent finite inclusion-exclusion on rational polynomials
with an honest denominator and with a cancellation step."""
from fractions import Fraction as F
from math import comb,gcd,prod
from itertools import combinations
if not __debug__:raise RuntimeError
P=(11,13,17,19,23,29)
B=5000
for w in (((2,3,1),(3,4,1),(4,5,1)),((7,2,3),(2,3,1)),((4,7,1),(7,10,1))):
    def f(b):
        z=F(b)
        for x,y,g in w:z=z*(z+g*y)/(x*g)
        return z.numerator
    roots={p:sum(f(i)%p==0 for i in range(p)) for p in P}
    hits=[sum(v%p==0 for p in P) for v in map(f,range(1,B+1))]
    exact=hits.count(0)
    for r in (0,2,4,6):
        upper=sum(sum((-1)**k*comb(j,k) for k in range(r+1)) for j in hits)
        assert upper>=exact
        estimate=error=0
        for k in range(r+1):
            for S in combinations(P,k):
                d=prod(S);m=prod(roots[p] for p in S)
                estimate+=F((-1)**k*B*m,d);error+=m
        assert abs(estimate-upper)<=error
    assert exact==upper
    print(w,exact,roots)
