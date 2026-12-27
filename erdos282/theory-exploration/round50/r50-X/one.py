# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite part of a single fresh denominator prime, with fixed exponents (1,2,3,5,8)."""
from math import isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
def A(x):return x**6+x**16
def B(x):return 81*x**2+121*x**4+36*x**10
def f(x):return -(1+x**10)*(81+121*x**2+36*x**8)
C=Counter()
for p in range(3,4097,2):
    if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
    for x in range(1,p):
        assert -A(x)*B(x)==x**8*f(x)
        if pow(f(x),(p-1)//2,p)==1:break
    else:raise AssertionError(p)
    y=next(y for y in range(1,p) if (A(x)+B(x)*y*y)%p==0)
    assert (2*y*B(x))%p and x%p
    C['odd primes']+=1;C['max first x']=max(C['max first x'],x)
assert B(1)==238 and A(1)==2 and (-119)%8==1
a,b,D=2000,20,30
assert 2*a*b>D*(a+b+20*D)
assert a<4096//2 and a-1+29*4097<D*(4097-21)
print(C,'slack',2*a*b-D*(a+b+20*D))
