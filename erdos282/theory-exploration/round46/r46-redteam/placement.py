# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Place blocks explicitly and count by site/color directly, without exponent reconstruction."""
from collections import Counter,defaultdict
from math import log,ceil
if not __debug__:raise RuntimeError()
for k,g,D in [(29,2,5),(53,2,11),(101,2,17)]:
    assert len({pow(g,i,k) for i in range(k-1)})==k-1
    # Enlarge X in this finite test so that the block spacing fits.
    m=k-1; X=40*k
    occupied={};last={};pos=X
    for r in range(k):
        for j in range(4):
            a=3*m*j//4
            origin=3*((pos+2)//3)
            for i in range(a,a+3*m//4+D):
                if i%3==0:continue
                x=origin+i
                label=(r+pow(g,i,k))%k
                assert x-last.get(label,-2*X)>2*X
                assert x%3==i%3 and x not in occupied
                occupied[x]=label;last[label]=x
            pos=origin+a+3*m//4+D+2*X
    assert max(occupied)+D+4<X*X//2
    peak=0
    for d in range(1,D+1):
        pairs=Counter((v,occupied[x+d]) for x,v in occupied.items() if x+d in occupied)
        assert max(pairs.values())<=3
        peak=max(peak,max(pairs.values()))
        if d%3==2:
            assert len(pairs)==k*(k-1)
            assert all(x%3==2 for x in occupied if x+d in occupied)
    print(k,len(occupied),peak)
