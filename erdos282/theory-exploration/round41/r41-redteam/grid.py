# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test actual reduced grids, not prime residues stitched into a trajectory.
Deliberately small marker threshold; recurrence counterexamples are retained."""
from math import gcd,isqrt,prod
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
ps=(3,7,11,19,23,31,43,47,59,67,71,79,83,103,107,127)
C=Counter()
for q in (191,256,343,625,1009,1331,2401):
    for b in range(1,q*16//25+1):
        if gcd(b,q)!=1:continue
        y=F(b,q);C['inputs']+=1
        assert 1+y-F(1)==y
        w=[]
        while y:
            n=max((w[-1] if w else 1)+1,isqrt((y.denominator-1)//y.numerator)+1)
            if n>q**3:break
            w.append(n)
            y-=F(1,n*n)
        assert sum((F(1,z*z) for z in w),y)==F(b,q)
        if not y:C['ended']+=1
        for p in ps:
            if q%p==0:continue
            early=[n for n in w if n**3<=q and n%p==0 and n%(p*p)]
            if not early:continue
            if sum(n%p==0 for n in w)>1:
                C['repeat']+=1
                s=-y*p*p
                if s.denominator%p==0 or s.numerator*pow(s.denominator,-1,p*p)%(p*p)!=pow(early[0]//p,-2,p*p):
                    C['failure if repeat ignored']+=1
                continue
            s=-y*p*p
            assert s.denominator%p and y
            r=s.numerator*pow(s.denominator,-1,p*p)%(p*p)
            assert r==pow(early[0]//p,-2,p*p)
            C['verified']+=1
assert C['failure if repeat ignored'] and C['verified']
print(C)
