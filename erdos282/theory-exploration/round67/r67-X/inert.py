# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""The sole predecessor z cannot discharge inert parts of the primitive direction."""
from math import gcd
from fractions import Fraction as F
if not __debug__:raise RuntimeError
def inert(n):
    k=1
    for p in range(3,n+1,4):
        if all(p%i for i in range(2,p)):
            while n%p==0:n//=p;k*=p
    return k
I={a:inert(a) for a in range(1,101)}
checks=0
for u in range(1,31):
    for v in range(u+1,101):
        if gcd(u,v)>1:continue
        for g in (1,3,5,11):
            R=F(1,(g*u)**2)+F(1,(g*v)**2)
            for z in range(1,21):
                B=(R+F(1,z*z)).denominator
                assert B%(I[u]*I[v])**2==0
                checks+=1
print('inert primitive persistence tests including nongreedy triples',checks)
