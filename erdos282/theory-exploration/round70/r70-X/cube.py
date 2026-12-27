# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import isqrt,gcd
from fractions import Fraction as F
if not __debug__:raise RuntimeError
rows=0
for D in range(2,28):
    if isqrt(D)**2==D:continue
    for B in range(1,36):
        for T in range(B+1,1000):
            s=isqrt(D*(T*T-B*B))
            if s*s!=D*(T*T-B*B):continue
            r=F(s*B*(2*T+B),(T+B)*(2*T-B))
            S,t=r.numerator,r.denominator
            V=D*B*B*t*t-S*S
            assert V>0
            # v^3=(4(T/B)^3-3T/B)+sqrt(D)*...;
            # real part of (t B sqrt(D)+S)^2/V
            assert F(t*t*B*B*D+S*S,V)==4*F(T,B)**3-3*F(T,B)
            rows+=1
print(rows,'Pell-type controls')
