# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from fractions import Fraction as F
from math import lcm
for mask in range(128):
    a=lambda i: (mask>>i)&1
    if a(5)!=a(0) or a(6)!=a(1):continue
    if all(a(i)<=a(i+2) for i in range(5)) or all(a(i)==a(i+2) for i in range(4)):
        assert mask in (0,127)
L=35
for m in range(9,501,2):
    assert m*(m-2)<=2*L and F(1,L)+F(1,m)<F(1,3)
    L=lcm(L,m)
d=F(2,35)
width=[]
for n in (19,223,37075,1099607425):
    assert F(1,n)<=d<F(1,n-2)
    width.append(F(1,n-2)-d)
    d-=F(1,n)
assert d==0 and min(width)==width[-1]
print('checked 128 patterns; greedy addition safe for u <',min(width))
