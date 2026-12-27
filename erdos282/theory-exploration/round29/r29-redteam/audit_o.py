# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check arbitrary slopes via the derivative-free p^2 lifting test,
and compare exceptional residues with the rational critical orbit."""
from math import isqrt,gcd
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
def prim(p):return not any(p%d==0 for d in range(2,isqrt(p)+1))
def singular(k):
    y=F(k-1,2)
    for j in range(k,0,-1):y=y*(j-1-y)/j
    return y+1
H=[None]+[singular(k) for k in range(1,18)]
assert all(H[1:])
C=Counter()
for p in range(3,70,2):
    if not prim(p):continue
    for A,v in [(2,1),(4,1),(7,3),(8,3),(9,5),(12,7)]:
        if not v%p:continue
        i=next(j for j in range(p) if not (A+v*j)%p)
        if i==0:continue
        mod=p*p
        pre=[pow(A+j*v,-1,mod) for j in range(i)]
        for b in range(1,p):
            y=b;crit=[]
            for j in range(i):
                if (2*y+A+(j+1)*v)%p==0:crit.append(i-j)
                y=y*(y+A+(j+1)*v)*pre[j]%mod
            if (y+v)%p:continue
            lift=[]
            for t in range(p):
                y=b+p*t
                for j in range(i):y=y*(y+A+v*(j+1))*pre[j]%mod
                lift.append(y)
            if not crit:
                assert len(set(lift))==p and (-v-A-i*v)%mod in lift
                C['nonsingular']+=1
            else:
                assert len(set(lift))==1
                for k in crit:
                    if k<len(H):
                        assert H[k].numerator%p==0
                        C['small lag certificates']+=1
                C['singular']+=1
            if (b+v)%p==0 and (A-v)%p:assert not crit
assert all(C[x] for x in ['nonsingular','singular','small lag certificates'])
print('PASS',sorted(C.items()))
