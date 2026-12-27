# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exhaust possible normalized first changes after five identical steps."""
from math import isqrt,gcd
from collections import Counter
if not __debug__:raise RuntimeError('assertions required')
def candidate(x,z):
    # A,A,C with A=x^2, C=z^2.
    for d in [x*x+8*x*z,x*x-8*x*z]:
        if d>=0 and isqrt(d)**2==d:return True
    return False

def roots(p,x,z):
    live={-pow(z*pow(x,-1,p),2,p)%p}
    for j in range(1,6):
        live={b for b in range(p) if (b*(j-1-b)*pow(j,-1,p))%p in live}
        if not live:return j
    return 0

def proof():
    pairs={(x,z) for x in range(1,1000,2) for z in range(1,1000,2)
           if x!=z and gcd(x,z)==1 and candidate(x,z)}
    primes=[p for p in range(7,200) if all(p%i for i in range(2,isqrt(p)+1))]
    found={}
    for x,z in sorted(pairs):
        for p in primes:
            if x*z%p and (depth:=roots(p,x,z)):
                found[x,z]=p,depth;break
    assert pairs==found.keys() and len(found)==296
    print('PASS surviving transition ratios',len(found),'maximum witness prime',max(p for p,j in found.values()))
    print('first-prime depth histogram',sorted(Counter(j for p,j in found.values()).items()))
    return found
if __name__=='__main__':proof()
