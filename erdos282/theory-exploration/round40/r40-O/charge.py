# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Tight-event envelope test for the clipped potential, including arbitrary-sized jumps."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
if not __debug__:raise RuntimeError()
C=Counter()
for X in (100,101,137,300,1009):
    t=F(2,X*X)
    V=lambda y:max(X,y)-50
    for r,l in product((1,2,3,5,8,15),list(range(10))+[17,32,63,127,256]):
        b=2**l
        c=12*(2*b-1)
        # z <= A*y + B. Check just either side of the changes of regime.
        A=F(2*b,X**(2*r)); B=F(c,X**(2*r-2))
        points={2,X-1,X,X+1,X**(2*r+3)}
        for cut in (2,X):
            y0=(cut-B)//A
            points.update(y0+i for i in (-1,0,1,2))
        for y in sorted(points):
            if y<2 or (y<X and l==0):continue
            zmax=(A*y+B).__ceil__()-1
            if zmax<2:continue
            for z in {2,min(X-1,zmax),zmax}:
                assert V(z)<=b*t**(r-int(z<X)-int(l>=2))*V(y)
                C['events']+=1
                if r>=2 and z<X:C['multiple-low']+=1
                if l>=2 and z>=X:C['jump-high']+=1
print(C)
