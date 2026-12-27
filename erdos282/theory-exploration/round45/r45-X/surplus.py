# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite tests of a prefix certificate for excess in R44(5), including higher later powers."""
from itertools import combinations_with_replacement
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for typ in ['split','inert','two']:
    n={'split':2,'inert':3,'two':5}[typ]
    for size in range(1,10):
        for r in combinations_with_replacement(range(5),size):
            for h in range(max(1,max(r)),7):
                for f in range(2*h+1):
                    cost=2*h if typ=='split' else 3*h
                    if typ=='two':
                        cost+= (2*h-1 if not f else 0)
                        cost-=f
                    elif f==2*h: cost=h
                    hits=1 if f==2*h else 3 if typ=='inert' else 4 if typ=='two' and 2*h-f>=2 else 2
                    add=max(0,hits-r.count(h))*h
                    if typ=='two' and not f and h>1 and r.count(h)<8 and h-1 not in r:
                        add+=h-1
                    a=sum(r)+add-cost
                    b=sum(r[:-n])
                    assert a>=b,(typ,r,h,f,a,b)
                    C[typ]+=1
print(C)
