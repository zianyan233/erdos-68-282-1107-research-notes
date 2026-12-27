# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent forward images. Compute the entire image at depth five;
no derivative or simplicity condition is imposed."""
from math import gcd,isqrt
if not __debug__:raise RuntimeError('assertions required')
L=range(1,1000,2)
pairs=set()
for a in L:
    A=a*a
    for c in L:
        if a==c:continue
        if any(n>=0 and isqrt(n)**2==n for n in (A*A+8*A*a*c,A*A-8*A*a*c)):
            g=gcd(a,c)
            pairs.add((a//g,c//g))
assert len(pairs)==296
live=set(pairs)
for q in (7,11,13,17,19,23,29,31,37,41,43,47,53,59):
    image=set(range(q))
    for j in range(5,0,-1):
        image={(x*(j-1-x)*pow(j,-1,q))%q for x in image}
    live={pair for pair in live if pair[0]*pair[1]%q==0 or
          (-pair[1]**2*pow(pair[0]**2,-1,q))%q in image}
assert not live
print('PASS independent forward elimination of all',len(pairs),'ratios using primes up to 59')
