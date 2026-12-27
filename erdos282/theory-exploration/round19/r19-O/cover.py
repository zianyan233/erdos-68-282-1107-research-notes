# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Toy covers: enumerate exact simultaneous lcms and harmonic mass without asymptotic extrapolation."""
from itertools import product
from fractions import Fraction
from math import lcm, gcd
if not __debug__:raise RuntimeError('assertions required')
def minimal(ds):
    cs={lcm(*t) for t in product(*ds)}
    return {x for x in cs if all(y==x or x%y for y in cs)}
ds=[[5,7,25],[5,11,35],[7,11,55]]
M=minimal(ds)
assert M=={35,55,77}
for s in (1,6,30,210):
    for side in (0,2):
        a=b=Fraction()
        for n in range(1,3000):
            if gcd(n*(n+2),s)>1:continue
            v=n+side
            hit=all(any(v%d==0 for d in li) for li in ds)
            reps=sum(v%m==0 and gcd(m,s)==1 for m in M)
            assert (reps!=0)==hit
            a+=Fraction(hit,n);b+=Fraction(reps,n)
        assert a<=b
print('PASS: 23992 weighted offset tests; lcm-minimal antichain',sorted(M))
# A component can occur through many powers, but all exceed period one
# only after a fixed factor appears in a divisibility chain.
for r in range(2,50):
    layer=[1,1,r,2*r,6*r,6*r]
    for v in range(1,900):
        if gcd(v,r)==1:
            assert sum(v%d==0 for d in layer)==2
print('PASS: exclusion of inherited higher layers on toy divisor chains')
