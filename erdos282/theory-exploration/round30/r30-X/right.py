# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact near-square and right-triangle identities on strict roots."""
from fractions import Fraction as F
from math import isqrt,gcd
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for a in range(1,9):
    for n in range(5,230):
        for step in range(1,(2*n-1)*a):
            if gcd(step,a)>1:continue
            # next reciprocal square is n^4*a/step - n^2
            x=n**4*a-n*n*step
            m=isqrt(x//step)+1
            if step*(m-1)**2==x:continue
            Y=isqrt(n*n+m*m)
            if Y*Y!=n*n+m*m:continue
            k=Y-m;h2=F(step,a);H2=m*m-F(x,step);d=4*k*k-h2
            assert n*n==k*(2*Y-k)
            assert h2*H2==Y*(4*k**3-d*Y)-k**4
            if k>=2:assert d>0
            C['all']+=1;C['unit']+=a==1;C['exact']+=d==0;C['large k']+=k>=2
print('PASS',sorted(C.items()))
