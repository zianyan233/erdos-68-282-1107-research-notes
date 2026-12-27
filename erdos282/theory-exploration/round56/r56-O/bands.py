# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Dirichlet arc, translated gaps, and slope multiplicities on the inverse lift."""
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for P in (1009,4001,10007):
    for T in (2,4,8):
        D=72*T
        for v in range(1,P,11):
            resonant=any(min(j*v%P,(-j*v)%P)*D<=10*P for j in range(1,3*T+1))
            H=[]
            for d in range(D+(-D+2)%3,2*D+1,3):
                j=d*v//(3*P)+1
                if 3*P<4*T*(3*j*P-d*v)<5*P:H.append(F(j,d))
            C[T,resonant,'pairs']+=1
            C[T,resonant,'miss']+=int(not H)
            if H:C[T,resonant,'all proportional']+=int(len(set(H))==1)
print(C)
