# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""One local obstruction test per prime not dividing D."""
from fractions import Fraction
from math import isqrt
if not __debug__:raise RuntimeError
share=Fraction(1)
for p in range(3,72,2):
    if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
    B={p-1}
    for a in range(p-1,1,-1):
        B={b for b in range(p) if b*(b+a+1)*pow(a,-1,p)%p in B}
    allowed={c for c in range(p) if any((c*f*f-2*f)%p in B for f in range(p))}
    assert allowed=={c for c in range(p) if any((j*j-1-c*b)%p==0 for b in B for j in range(p))}
    share*=Fraction(len(allowed),p)
    if len(allowed)<p:print(p,len(B),'excluded',sorted(set(range(p))-allowed))
print('share assuming no small D primes',share)
