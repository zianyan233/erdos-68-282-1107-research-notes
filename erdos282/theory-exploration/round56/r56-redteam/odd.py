# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Stress shrinking arcs against translated rational grids, and collapsed slopes."""
from fractions import Fraction as F
from collections import Counter
from math import gcd
from random import Random
if not __debug__:raise RuntimeError()
rng=Random(282)
C=Counter()
for T,S in [(1,1),(1,5),(3,3),(7,2)]:
    f=T*S;D=12000*f
    for i in range(8):
        P=1000000007
        v=rng.randrange(1,3*P)
        b=min(range(1,D//10+1),key=lambda j:min(v*j%P,-v*j%P))
        a=F(round(F(v*b,P)),b);b=a.denominator
        assert abs(a-F(v,P))*b*(D//10)<=1
        y=F(1,2)+F(2*rng.randrange(6*S)+1,8*S)
        c=1+F(2*rng.randrange(100*S)+1,200*S)
        lo=(y-F(1,32*S))/(c*T);hi=(y+F(1,32*S))/(c*T)
        assert 0<lo<hi<2
        for z in (c-F(1,200*S),c+F(1,200*S)):
            for endpoint in (lo,hi):
                assert abs(z*T*endpoint-y)<=F(1,16*S)
        hits=[];cell=Counter()
        for k,d in enumerate(range(D+(2-D)%3,2*D+1,3)):
            j=d*v//(3*P)+1
            t=3*j*P-d*v
            if lo.numerator*P<=t*lo.denominator and t*hi.denominator<=hi.numerator*P:
                hits.append((d,F(j,d)));cell[k//b]+=1
        for block in range((k+1)//b):
            assert abs(cell[block]-b*(hi-lo)/3)<=2+F(2*b,D//10)
            C['blocks']+=1
        C['hits']+=len(hits)
        C['boxes']+=1
# Slope repetitions at a nonzero arc away from zero: the arc width matters
for S in (8,40,80):
    D=12000*S;P=1000000007
    r=5;v=round(P*(F(3,r)-F(2,3*D)))
    lo=1-F(1,32*S);hi=1+F(1,32*S)
    ds=[d for d in range(D,2*D+1,r) if d%3==2 and lo<=F(3*d//r)-F(d*v,P)<=hi]
    assert len(ds)>4
    assert abs(3-F(r*v,P))<=(hi-lo)/(len(ds)-1)
    C['repeated']+=len(ds)
print(C)
