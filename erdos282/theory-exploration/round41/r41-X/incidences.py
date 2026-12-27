# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact early marker class counts and the off-diagonal error for CRT periods."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt
if not __debug__:raise RuntimeError()
def squares(p):
    return {pow(a,-2,p*p) for a in range(1,p*p) if a%p}
def hit(n,p,M):
    return n%p==0 and (n//p)%p!=0 and pow(n//p,-2,p*p) in M
C=Counter()
ps=(3,7,11,19,23,31,43)
for p in ps:
    s=squares(p)
    assert len(s)==p*(p-1)//2
    assert all(sum(a%p==b for a in s) in (0,p) for b in range(p))
    for h in (0,1,3,7):
        M={a for a in s if (13*a+7*h)%10<4}
        count=sum(hit(n,p,M) for n in range(p**3))
        assert count==2*len(M)
        C['full periods']+=1
        for q in ps:
            if q>=p:continue
            R={a for a in squares(q) if (a+h)%7<=3}
            D=(p*q)**3
            A=[p*a for a in range(1,p*p) if a%p and pow(a,-2,p*p) in M]
            B=[q*b for b in range(1,q*q) if b%q and pow(b,-2,q*q) in R]
            assert len(A)*len(B)==4*len(M)*len(R)
            for t in (123,2117):
                exact=sum(hit(n,p,M) and hit(n,q,R) for n in range(t,2*t))
                assert abs(F(exact,t)-F(len(A)*len(B),D))<=F(len(A)*len(B),t)
                C['paired interval']+=1
print(C)
