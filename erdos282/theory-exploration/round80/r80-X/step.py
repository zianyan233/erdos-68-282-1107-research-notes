# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd,isqrt
from fractions import Fraction as F
if not __debug__:raise RuntimeError
def b(x):
    n=x.denominator;t=1;p=2
    while p*p<=n:
        while not n%(p*p):t*=p;n//=p*p
        p+=1
    return t
rows=0;strict=0;guess=0
for n in range(1,90):
    for q in range(1,160):
        for u in (0,1,2,7,39):
            R=F(u,q);a=b(R+F(1,n*n));B=b(R);d=n//gcd(B,n)
            assert n*a%(B*d*d)==0
            rows+=1;strict+=n*a!=B*d*d;guess+=d>1
print('steps, strict budget, new factor',rows,strict,guess)
