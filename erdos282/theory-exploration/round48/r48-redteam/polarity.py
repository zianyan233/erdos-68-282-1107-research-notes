# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Audit both necessary signs against exact rational identities without drawing random digits."""
from math import prod
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def local(x,p):
    e=0
    while x.numerator%p==0:e+=1;x/=p
    while x.denominator%p==0:e-=1;x*=p
    return e,pow(x.numerator*x.denominator,(p-1)//2,p)
for p in [3,5,7,11,13]:
    for i in range(1,p):
        for j in range(1,p):
            for a in (F(1),F(p),F(1,p)):
                for b in (F(1),F(p),F(1,p)):
                    U=i*a*a;V=j*b*b
                    if local(U+V,p)[0]==1:
                        assert pow(-i*j,(p-1)//2,p)==1
                        C['cut']+=1
                    for x,y in [(p*U,V),(p*V,U)]:
                        if local(x+y,p)[0]==0:
                            assert local((x+y)/y,p)==(0,1)
                            C['earlier']+=1
    # No shared-support restriction from a symmetric difference at a common factor.
    assert all((a^b)==((a^m)^(b^m)) for a in range(16) for b in range(16) for m in range(16))
    # Mark probabilities directly over a mod p^2 with a fixed list of distinct partial sums.
    for m in range(1,p):
        seq=[0,1,1+pow(m,-2,p*p)]
        if len({c%p for c in seq})<3:continue
        hits=Counter()
        for a in range(p*p):
            for j,c in enumerate(seq):
                if (a-c)%p==0 and (a-c)%(p*p):
                    assert all((a-w)%p for w in seq if c!=w)
                    hits[j]+=1
        assert list(sorted(hits.values()))==[p-1]*3
        C['marked slices']+=1
assert C['earlier'] and C['cut']
print(C)
