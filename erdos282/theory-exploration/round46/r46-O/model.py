# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Abstract colored blocks, not prime multiples. Test the limits of the two-point bounds."""
from collections import Counter
from math import gcd
if not __debug__:raise RuntimeError()
for k,D in [(101,11),(197,23),(401,47)]:
    m=k-1
    assert m%4==0 and gcd(3,m)==1 and D<m//4
    g=next(i for i in range(2,k) if len({pow(i,j,k) for j in range(m)})==m)
    blocks=[]
    for j in range(4):
        a=3*m*j//4
        seq=[(i,pow(g,i,m+1)) for i in range(a,a+3*m//4+D) if i%3]
        assert len(set(v for i,v in seq))==len(seq)
        blocks.append((a,dict(seq)))
    worst=0
    for d in range(1,D+1):
        gaps=Counter()
        main=Counter()
        for a,seq in blocks:
            for i,z in seq.items():
                if i+d not in seq:continue
                diff=(seq[i+d]-z)%k
                gaps[diff]+=1
                if i<a+3*m//4 and i%3==2:main[diff]+=1
        assert max(gaps.values())<=3 and 0 not in gaps
        if d%3==2:assert set(main)==set(range(1,k)) and set(main.values())=={1}
        worst=max(worst,max(gaps.values()))
    print('k,D,primitive,maximum short-gap multiplicity,occupied',k,D,g,worst,k*sum(len(seq) for a,seq in blocks))
