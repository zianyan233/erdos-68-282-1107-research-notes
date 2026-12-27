# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check scaling across prime subsets and conditional uniformity with
second digits revealed. Build rational starts and subtract the actual pair."""
from fractions import Fraction as R
from math import gcd,isqrt
from collections import defaultdict
if not __debug__:raise RuntimeError
D=11*19
N=0
for u in (15,81,129,195):
    lifts=defaultdict(set)
    for j in range(1,D**2+1):
        t=u+D*j;n=t*t-t-1;m=t*n-t+1
        h=n//D
        if gcd(D,h)>1:continue
        S=R(t,n*m)
        for a in (n,m):
            assert a==isqrt((S.denominator-1)//S.numerator)+1
            S-=R(1,a*a)
        def scaled(d):
            z=-d*d*S
            return z.numerator*pow(z.denominator,-1,d*d)%(d*d)
        V=scaled(D)
        for p in (11,19):
            assert V%(p*p)==scaled(p)*(D//p)**2%(p*p)
        lifts[t%(D*D)].add(V)
        N+=1
    assert len(lifts)==180
    assert all(len(v)==D and len({x%D for x in v})==1 for v in lifts.values())
print('joint lifts',N,'conditional sets',4*len(lifts))
