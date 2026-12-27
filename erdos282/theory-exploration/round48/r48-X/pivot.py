# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Condition at a prime private to S_j. Check the transition for the character of a real earlier state."""
from math import isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for p in range(3,201,2):
    if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
    squares={x*x%p for x in range(1,p)}
    def ch(a):return 0 if a%p==0 else 1 if a%p in squares else -1
    vals=[pow(m,-2,p) for m in range(1,p)]
    for b in range(p):
        total=sum(ch(b+t) for t in vals)
        assert total==(p-1 if b==0 else -1-ch(b))
        C['slices']+=1
        # t=1 for a single reverse step degenerates to a fixed square (good for inert primes).
        if b:
            n=sum(ch(-b-t)==-1 for t in vals)
            assert abs(2*n-(p-1))<=4
            C['nonconstant']+=1
    # A forward difference flips the sign and is a witness to failure of a symmetric extension.
    assert all(ch(-(-r))==1 for r in vals)
    C['forward obstructions']+=1
print(C)
