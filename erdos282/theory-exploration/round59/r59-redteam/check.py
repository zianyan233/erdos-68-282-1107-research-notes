# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check branch rows without CRT helper, and audit the exponent arithmetic."""
from math import gcd
from fractions import Fraction as Q
if not __debug__:raise RuntimeError()
for C,ds,allowed in [(2,(1,-1,7,7),{2,3}),(3,(2,Q(-4,3),Q(13,2),12),{5,11}),(3,(1,Q(-1,3),3,Q(11,5)),{7,13,17,19,23,29,31,37})]:
    b=-3
    k=C-3
    for d,dest in zip(ds,(C,C-1,C+2,C+5)):
        assert k*d-b==dest
        b*=d
        for p in allowed:
            assert d.numerator%p and d.denominator%p and (b/ Q(3)).numerator%p and b.denominator%p
        k=dest
    print(C,b)
# columns t,u,W,x,y,C
D=(32,10,5,6,2,4)
j=(2,0,3,3,0,1)
def add(u,v):return tuple(a+b for a,b in zip(u,v))
def mul(k,v):return tuple(k*a for a in v)
box=add((1,1,0,1,1,1),j)
m1=(9,3,0,2,8,4)
m2=add((3,1,0,0,2,2),mul(4,j))
for v in (box,m1,m2):
    print(v,max(Q(a,b) for a,b in zip(v,D)))
    assert max(Q(a,b) for a,b in zip(v,D))<=(Q(2,3) if v==box else 4)
