# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent check of the two-colour event truncation and the zero-failure tilt."""
from fractions import Fraction as F
from itertools import product
from math import comb,prod
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for n in range(1,8):
    P=[(F(i+3,2*i+8),F(i+2,2*i+8)) for i in range(n)]
    tilt=F(0)
    for w in product((0,1,2),repeat=n):
        pr=prod(a if r==1 else b if r==2 else 1-a-b for (a,b),r in zip(P,w))
        c=w.count(1);d=w.count(2);m=c+d
        tilt+=pr*2**m*(not d)
        # f is zero if d>0, otherwise tests cardinality.
        f=lambda i,j:int(j==0 and i>=n//2)
        terms=[0]*(m+1)
        for i in range(c+1):
            for j in range(d+1):
                co=sum((-1)**(i+j-h)*comb(i,h)*f(h,0) for h in range(i+1))
                terms[i+j]+=comb(c,i)*comb(d,j)*co
        assert sum(terms)==f(c,d)
        for h in range(1,m+2):
            assert abs(f(c,d)-sum(terms[:h]))<=(1+3**h)*comb(m,h)
            C['events']+=1
    assert tilt==prod(1+a-b for a,b in P)
    C['tilts']+=1
print(C)
