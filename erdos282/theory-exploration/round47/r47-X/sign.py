# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check the local obstruction, including nonminimal p-orders and partial returns."""
from fractions import Fraction as F
from collections import Counter
if not __debug__: raise RuntimeError('assertions required')
counts=Counter()
def unit(r,p):
    r=F(r);v=0
    while r.numerator%p==0: r/=p;v+=1
    while r.denominator%p==0: r*=p;v-=1
    return v,r.numerator*pow(r.denominator,-1,p)%p
for p in [3,7,11,19,23,31]:
    for h in [1,2]:
        if h==2 and p>11:continue
        mod=p**(2*h)
        # x = p^h u: only the inverse unit square contributes at this precision.
        vals={pow(u,-2,mod):u for u in range(1,mod) if u%p}
        for a in range(1,5):
            if a%p==0:continue
            target=-pow(a,-2,p*p)*p**(2*h-2)%mod
            hits=0
            for b in list(vals)[:200]:
                for c in ([0] if h==1 else list(vals)[:13]):
                    t=(target-b-c)%mod
                    if t not in vals: continue
                    roots=[p**h*vals[r] for r in (b,c,t) if r]
                    S=sum(F(1,x*x) for x in roots)
                    assert unit(S+F(1,(p*a)**2),p)[0]>=0
                    for e in [0,F(1,p+1)**2,F(1,p+2)**2]:
                        v,w=unit(S+e,p)
                        assert v==-2 and pow(w,(p-1)//2,p)==p-1
                        counts['sign h='+str(h)]+=1
                    if h==1:
                        x,y=roots
                        assert unit(x*x+y*y,p)[0]==2
                        assert pow(unit(x*x+y*y,p)[1],(p-1)//2,p)==p-1
                    hits+=1
            if h==1: assert hits
assert counts['sign h=2']
print(counts)
