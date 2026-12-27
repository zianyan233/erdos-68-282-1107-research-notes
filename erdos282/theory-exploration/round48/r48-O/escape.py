# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Look for geometrically missing demands using only real prime pairs, both orientations."""
from math import isqrt,gcd
from collections import Counter
if not __debug__:raise RuntimeError()
for X in (307,1009,3001,10007):
    ps=[p for p in range(X,2*X) if all(p%i for i in range(2,isqrt(p)+1))]
    C=Counter()
    example=None
    for p in ps[:70]:
        for s in ps:
            if s<=p:continue
            C['pairs']+=1
            L=p*s
            z=s*pow(s,-1,p)-1
            z+=L*((1-z)*pow(L,-1,3)%3)
            assert z%p==0 and (z+1)%s==0 and z%3==1
            ds=range(8,101,3)
            lo=min(min((d*z)%(3*L),(-d-d*z)%(3*L))+d+4 for d in ds)
            if lo>X*X//2:
                C['missing']+=1
                if example is None:example=(p,s,lo)
                if s-p<=16:C['close']+=1
    print(X,C,'first',example)
