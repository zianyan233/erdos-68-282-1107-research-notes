# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Example with simultaneous primes: use w=1 and t^2-t-1 divisible by 11*19.
Compute all lifts in a common first-digit class, subtract both actual terms."""
from math import gcd
from collections import Counter
if not __debug__:raise RuntimeError
D=11*19
squares={i*i%(D*D) for i in range(D*D) if gcd(i,D)==1}
for u in range(D):
    if (u*u-u-1)%D:continue
    c=Counter()
    for j in range(1,D*D+1):
        t=u+D*j
        n=t*t-t-1;m=t*n-t+1;h=n//D
        if gcd(h,D)>1:continue
        R=(-(t-2)*pow(h*m,-2,D*D))%(D*D)
        assert R==(pow(h,-2,D*D)-D*t*pow(h*m,-1,D*D))%(D*D)
        c[R]+=1
    assert set(c)==squares and set(c.values())=={4}
    print(D,u,len(c),sum(c.values()))
