# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Enumerate y directly; check a sieve's complete-period mean and last-excess charging."""
from collections import Counter
from math import gcd
if not __debug__:raise RuntimeError()
C=Counter()
for p in [5,11,17,103]:
    for l in (1,3,5,10,22):
        if l%p==0:continue
        for c in (1,3,4):
            for lo in range(0,p,3):
                def good(v):return v%p!=0 and (c*pow(v*l,-1,p)-lo)%p<p//3
                num=sum((j-lo)%p<p//3 for j in range(1,p))
                for z in [50,107,1003]:
                    full=z//p
                    assert sum(map(good,range(z,2*z)))==full*num+sum(map(good,range(z+full*p,2*z)))
                    C['means']+=1
P=[11,13,17,19];S=[103,107,109,113,127,131]
for lo in (100,97191,123456789):
    hi=lo+11*103
    for d in range(8,62,3):
        actual=Counter()
        for y in range(lo,hi-d-3):
            if y%3!=2:continue
            for p in P:
                if y%p==0:
                    for s in S:
                        if (y+d)%s==0:actual[p,s]+=1
        for p in P:
            for s in S:
                z=next(t for t in range(0,3*p*s,p) if t%3==1 and (t+1)%s==0)
                assert actual[p,s]==int(lo+(d*z-lo)%(3*p*s)+d+4<=hi)
                C['translated']+=1
for D in [5,9,25,181,501]:
    for a in range(-450,110):
        for z in range(40,121):
            if not a<z<=a+D+27:continue
            assert any(a<w<=a+D and 0<=w<=160 for w in range(z-28,z+1))
            C['charges']+=1
print(C)
