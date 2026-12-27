# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check the small primes and the explicit multiplicity bound in the five-root construction."""
from math import isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
def f(y):return y*y+y**4+81*y**8+36*y**16
def G(y):return 1+y*y+81*y**6+36*y**14
C=Counter();hist=Counter()
for p in range(3,4097,2):
    if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
    for y in range(1,p):
        assert f(y)==y*y*G(y)
        if pow(-f(y),(p-1)//2,p)==1:break
    else:raise AssertionError(p)
    x=next(x for x in range(1,p) if (x*x+f(y))%p==0)
    assert x*y%p
    C['odd primes']+=1;hist[y]+=1
assert f(1)%8==7
a,b,D=1000,14,21
assert 2*a*b>D*(a+b+14*D)
p=4097
assert 2*a<p and a-1+p*(b-1)+14*(p-1)//2<D*(p-15)
print(C,'max first unit',max(hist),'dimension slack',2*a*b-D*(a+b+14*D))
print('F(1) mod 8',f(1)%8)
