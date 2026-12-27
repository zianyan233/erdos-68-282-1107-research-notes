# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite stress tests of the reflected barriers and the third inverse test."""
from collections import Counter
from math import isqrt
from itertools import combinations
if not __debug__:raise RuntimeError()
C=Counter()
for X in (250,1000,3600):
    ps=[p for p in range(X,X*11//10+1) if all(p%j for j in range(2,isqrt(p)+1))]
    for p,s in combinations(ps,2):
        for d in range(8,81,3):
            def get(p,s):
                y=p*((-d*pow(p,-1,s))%s)
                return y+p*s*(((2-y)*pow(p*s,-1,3))%3)
            u,v=get(p,s),get(s,p)
            assert u+v+d==3*p*s
            y=min(u,v)
            assert X<=y and y+d+4<2*X**2 and y%3==2 and (y+d)%3==1
            C['oriented pairs']+=1
for v in [1]+[-u for u in range(1,5000,2) if (u%3==2 or u%9==0 and u//9%3!=1)]:
    A=45+12*v;B=-27-12*v
    assert all(w<0 or isqrt(w)**2!=w for w in (A,B))
    C['test lists']+=1
    if abs(v)>90:continue
    for p in (101,103,107,109,113,127,131,137):
        for z in range(p):
            w=(z*(z-3)*pow(-3-v,-1,p))%p
            if w*w%p==9:
                assert (2*z-3)**2%p in (A%p,B%p)
                C['reversals']+=1
assert -27-12*(-9)==81
print(C)
