# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Residue model for sparse roots and private primes of positive remainders."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
# Early constants 0,1/16,1/16+1/81. Test two new root coordinates modulo p.
for p in (7,11,19,23,31,43):
    old=[0,pow(4,-2,p),(pow(4,-2,p)+pow(9,-2,p))%p]
    assert len(set(old))==len(old)
    count=[0]*5
    for x,y in product(range(1,p),repeat=2):
        z=(old[-1]+pow(x,-2,p))%p
        sums=old+[z,(z+pow(y,-2,p))%p]
        # ratio to uniform mod p: number of unique target assignments
        for i,s in enumerate(sums):
            count[i]+=int(sums.count(s)==1)
        C['unit pairs']+=1
    for c in count:
        assert c>=(p-1)**2-8*(p-1)
    if p==7:
        for a,x,y in product(range(p*p),repeat=3):
            if x%p==0 or y%p==0:continue
            v=a*pow(13,-1,p*p)% (p*p)
            states=[v,(v-pow(4,-2,p*p))%(p*p)]
            for n in (9,x,y):
                states.append((states[-1]-pow(n,-2,p*p))%(p*p))
            for i,s in enumerate(states):
                if s and not s%p and all(t%p for j,t in enumerate(states) if j!=i):
                    C[i]+=1
        assert all(C[i]==count[i]*p*p*(p-1) for i in range(5))
    print('p',p,'collision-free target pairs',count,'out of',(p-1)**2)
print(C)
