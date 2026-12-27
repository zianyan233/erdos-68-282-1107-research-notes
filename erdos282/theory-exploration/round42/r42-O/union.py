# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Overlaps for CRT triggers: exact moments in the product probability model."""
from fractions import Fraction as F
from itertools import combinations,product
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for m in (9,17,33,40):
    a=sum(j%3==1 for j in range(1,m-2))
    b=sum(j%3==2 for j in range(1,m-2))
    for n in range(2,9):
        ps=(41,43,47,53,59,61,67,71)[:n]
        W=sum(F(1,p) for p in ps)
        V=sum(F(1,p*q) for p,q in combinations(ps,2))
        u=v=w=F()
        for assignment in product(range(3),repeat=n):
            prob=F(1,3)
            for p,i in zip(ps,assignment):prob*=F([p-a-b,a,b][i],p)
            val=assignment.count(1)*assignment.count(2)
            u+=prob*(val>0);v+=prob*val;w+=prob*val*val
        assert v==F(2*a*b,3)*V
        assert v*v<=u*w
        assert w<=v*(1+2*m*W+(m*W)**2)
        C['sets']+=1;C['assignments']+=3**n
print(C)
