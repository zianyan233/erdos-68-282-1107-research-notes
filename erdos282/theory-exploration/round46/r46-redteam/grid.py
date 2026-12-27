# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Shared-prime numerator coordinate: exact main term and interval endpoints in the counting step."""
from fractions import Fraction as F
from collections import Counter
from math import gcd,lcm
if not __debug__:raise RuntimeError()
C=Counter()
for q in (12,18,45,56,60,125,137,192,231,625):
    for d in (1,4,6,8,9,15,25,36):
        period=lcm(q,d)
        freq=Counter(i%d for i in range(period) if gcd(i,q)==1)
        valid=[b for b in range(d) if gcd(b,gcd(q,d))==1]
        assert sorted(freq)==valid and len(set(freq.values()))==1
        C['shared']+=int(gcd(q,d)>1)
        tau=sum(q%l==0 for l in range(1,q+1))
        for a,h in [(0,1),(1,17),(q-5,q+19),(10**50+82,1151)]:
            I=Counter(x%d for x in range(a,a+h) if gcd(x,q)==1)
            for b in range(d):
                assert abs(I[b]-F(h*freq[b],period))<=tau
                C['intervals']+=1
        for l in range(1,q+1):
            if q%l:continue
            for b in range(d):
                test=[x for x in range(0,3*l*d,l) if x%d==b]
                assert bool(test)==(b%gcd(d,l)==0)
                assert all(v-u==lcm(l,d) for u,v in zip(test,test[1:]))
                C['progressions']+=1
print(C)
