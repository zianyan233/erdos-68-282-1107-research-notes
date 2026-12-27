# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Sanity checks for finite trimmed valuation laws. No data from terminal words."""
from fractions import Fraction as F
from math import comb,prod,isqrt,log
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError()
def z(p):return 5 if p==2 else 3 if p%4==3 else 2
def zero(p,r):
    return sum(F(comb(r,i)*(p-1)**(r-i),p**r) for i in range(min(z(p),r)+1))
for p,r in [(2,6),(3,5),(5,4),(7,5)]:
    M=p*p
    # Compress residues by exact valuation capped at two.
    c=Counter(0 if n%p else (1 if n else 2) for n in range(M))
    hist=Counter()
    for v in product(c,repeat=r):
        paid=sum(sorted(v,reverse=True)[z(p):])
        hist[paid]+=prod(c[i] for i in v)
    assert F(hist[0],M**r)==zero(p,r)
    assert sum(hist.values())==M**r
    print('p,r,zero',p,r,zero(p,r))
for r in (10,30,80,140):
    ps=[p for p in range(2,4*r+1) if all(p%j for j in range(2,isqrt(p)+1))]
    lz=sum(log(float(zero(p,r))) for p in ps)
    print('r, truncated log P0, -r loglog r',r,round(lz,3),round(-r*log(log(r)),3))
