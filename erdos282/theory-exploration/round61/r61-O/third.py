# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""At the third moving center test the discriminants, including failures of overbroad versions."""
from math import isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
c=Counter()
for v in range(1,300,2):
    D=(45-12*v,12*v-27)
    square=any(x>=0 and isqrt(x)**2==x for x in D)
    if v%3:assert not square
    if square:c['trivial']+=1
    for p in range(5,211):
        if any(p%j==0 for j in range(2,isqrt(p)+1)):continue
        if (v-3)%p==0:continue
        roots=any(((v-3)*g*g+3*g+3*h)%p==0 for g in range(p) for h in (1,-1))
        symbols=any(pow(d,(p-1)//2,p)!=p-1 for d in D)
        assert roots==symbols
        if v%3:c['possible' if roots else 'forbidden']+=1
print(c)
print('square exceptions',[v for v in range(1,100,2) if 12*v>=27 and isqrt(12*v-27)**2==12*v-27])
