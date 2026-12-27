# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import prod
if not __debug__:raise RuntimeError
for m in range(1,48):
    u=[3+2*(j%9) for j in range(m+1)]
    a=[2+j%4 for j in range(m+1)]
    g=[1+2*(j%3) for j in range(m)]
    R=prod(F(u[j]**2*a[j],u[j+1]*g[j]*a[j+1]) for j in range(m))
    assert R==prod(F(u[j],g[j]) for j in range(m))*F(u[0]*a[0],u[m]*a[m])
print('47 exact boundary identities (synthetic cofactors)')
