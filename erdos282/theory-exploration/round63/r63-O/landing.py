# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test survival of a clean high loss to 4 with 3 in the denominator.
All heads up to 13 have g=1 unless 3 is spent or some prime >=5 is cancelled.
Enumerate every g including possible spend of 3, not a no-drop model."""
from math import gcd
if not __debug__:raise RuntimeError
def paths(a,U):
    p=[]
    for g in range(1,a,2):
        for z in range(2,min(2*a//g+1,a+4)):
            if g*z>=2*a or z%2==a%2 or gcd(a,z)>1:continue
            if g%3==0:
                # If 3 survives the cancellation it still excludes a multiple of three.
                if g%9 and z%3==0:continue
            elif z%3==0:continue
            if not any((U*r*r-g*z+a)%(2*a)==0 for r in range(1,2*a,2)):continue
            p.append((z,g))
    return p
for a in range(1,9,2):
    # g=P^2 before 4: use the signed RAW change divided by P^2,
    # by rescaling the odd root in the two-step relation.
    # Equivalently B=a-4 mod8 so z=4-B mod8 for g=1.
    print(a,[(z,g) for z,g in paths(4,-a+4) if (g*z-(8-a))%8==0])
for x,U in [(5,1),(4,-1),(7,3),(10,3),(13,3)]:
    print('at',x,'incoming',U,'exits',paths(x,U))
