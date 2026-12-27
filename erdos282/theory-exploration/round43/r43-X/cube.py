# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact one- and two-row private-event law for the entire subset family."""
from itertools import product
from collections import Counter
from fractions import Fraction as F
from math import prod
if not __debug__: raise RuntimeError()
def subset(values,p):
    out=[0]
    for v in values: out += [(x+v)%p for x in out]
    return out
one=[];two=[]
for p in [11,19,23,31,43,47,59,67,71,79,83,103]:
    old=[pow(x,-2,p) for x in (5,13)]
    if len(set(subset(old,p)))!=4:continue
    n=16
    count=[0]*n
    for x,y in product(range(1,p),repeat=2):
        s=subset(old+[pow(x,-2,p),pow(y,-2,p)],p)
        C=Counter(s)
        for i,u in enumerate(s): count[i]+=int(C[u]==1)
    rates=[F(c*(p-1),p**4) for c in count]
    assert all(0<=1/p-float(v)<=(2*n+3)/p**2 for v in rates)
    one.append(1-rates[0]);two.append(1-rates[1])
    assert 0<=rates[0]+rates[1]<=1
    print(p,min(count),max(count),'of',(p-1)**2)
assert any(x<1 for x in one)
both=prod(x+y-1 for x,y in zip(one,two))
assert 0<both<prod(one)*prod(two)
print('joint miss, product of marginals:',float(both),float(prod(one)*prod(two)))
