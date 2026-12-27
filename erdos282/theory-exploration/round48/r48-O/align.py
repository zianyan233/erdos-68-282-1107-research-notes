# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check a lower-half escape using all supplied primes together, not just a particular pair."""
from math import isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
for p in [101,103,151,179]:
    Y=30000013
    ss=[s for s in range(1+3*p*((Y-1+3*p-1)//(3*p)),Y+Y//p+1,3*p)
        if all(s%i for i in range(2,isqrt(s)+1))]
    assert len(ss)>=8
    large=sorted(n*s for s in ss for n in range(1,p//2+1) if 2*n*s<=p*Y)
    assert min(b-a for a,b in zip(large,large[1:]))>p//10
    bad=0
    for t in large:
        for d in range(8,p//10+1,3):
            bad+=int((t%3==1 and (t-d)%p==0) or (t%3==2 and (t+d)%p==0))
    assert not bad
    print('p',p,'large primes',len(ss),'multiples',len(large),'oriented pairs',bad)
