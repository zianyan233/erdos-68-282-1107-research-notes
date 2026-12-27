# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd
if not __debug__:raise RuntimeError
rows=[0,0,0]
for j in (-3,-1,1,3):
    for d in range(1,35,2):
        for f in range(-d,d+1):
            if not f:continue
            E=9*j**3*(3*(d-j)-f)**2
            for C in (10**8+7,10**8+13,10**8+33):
                if gcd(C,3*j*f)>1:continue
                y=E*pow(f**4,-1,C)%C
                for raw in (y,C+y):
                    if not 0<raw<2*C:continue
                    r=raw-C;rows[0]+=1
                    if r*f**4==E:rows[1]+=1
                    else:
                        assert abs(r)*f**4>=C-abs(E)
                        rows[2]+=1
print('raw, exact, macroscopic',rows)
