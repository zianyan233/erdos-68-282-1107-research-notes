# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check the complete-period and small-prime averages used for variable Delta."""
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
def jac(a,n):
    if not n%2:return 0
    z=1;a%=n
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):z=-z
        if n%4==a%4==3:z=-z
        a,n=n%a,a
    return z if n==1 else 0
c=Counter()
for d in range(1,35):
    if any(d%(j*j)==0 for j in range(2,isqrt(d)+1)):continue
    for e in range(1,d):
        if any(e%(j*j)==0 for j in range(2,isqrt(e)+1)):continue
        assert sum(jac(d,n)*jac(e,n) for n in range(1,8*d*e+1))==0
        c['distinct kernels']+=1
for p in (7,11,19,23,31,43):
    for X in range(p):
        for w in range(1,8):
            if w%p==0:continue
            s=sum(jac(Y*Y+4*w*w*X*X,p) for Y in range(p))
            assert s==(-1 if X else p-1)
            c['complete sums']+=1
print(c)
