# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import prod,isqrt
if not __debug__:raise RuntimeError
# Exact algebraic checks of the deformation, no assumption of integral realizability.
rows=0
for V in (2,3,7,11):
    for W in range(15,600):
        n=isqrt(W*W//V)+1
        x=F(n)
        shifts=sorted({F(isqrt((q*W)**2//V)+1,q)-x for q in range(1,20)})
        if len(shifts)<4: continue
        t=(V*x*x-W*W)/x
        for r in shifts:
            lhs=(V*(x+r)**2-W*W)/x
            assert lhs==t+2*V*r+V*r*r/x>0
            rows+=1
        # center instead on smallest direction to keep leading factors positive
        u=x+shifts[0];b=(V*u*u-W*W)/u
        R=[z-shifts[0] for z in shifts[:4]]
        assert all(b+2*V*r>0 for r in R)
        k4=prod(V*(u+r)**2-W*W for r in R)/W**4
        assert prod(b+2*V*r+V*r*r/u for r in R)==k4*(V-b/u)**2
print('exact shifted factors',rows)
