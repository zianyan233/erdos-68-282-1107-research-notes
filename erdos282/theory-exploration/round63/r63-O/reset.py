# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Project the forced +3 prefix back to the pre-loss height at primes <=64."""
from math import prod,gcd
from fractions import Fraction
if not __debug__:raise RuntimeError
def restrictions(p):
    end=next(a for a in range(4,3*p+4,3) if a%p==0)
    if end>64:return None
    S={p-3}
    for a in range(end-3,3,-3):
        S={b for b in range(p) if b*(b+a+3)*pow(a,-1,p)%p in S}
    assert S=={(-7-b)%p for b in S}
    assert p-3 in S and p-4 in S and not {0,(-7)%p}&S
    ok={c for c in range(p) if any((c*f*f-4*f)%p in S for f in range(p))}
    assert ok=={c for c in range(p) if any((r*r-4-c*b)%p==0 for r in range(p) for b in S)}
    return S,ok
ratio=Fraction(1,8)
for p in range(5,65,2):
    if any(p%i==0 for i in range(2,p)):continue
    r=restrictions(p)
    if r is None:continue
    S,ok=r
    if len(ok)<p:print(p,sorted(S),len(ok),sorted(set(range(p))-ok))
    ratio*=Fraction(len(ok),p)
print('relative to all heights before 3-test',ratio,float(ratio))
print('including 3-test',ratio*Fraction(2,3))
