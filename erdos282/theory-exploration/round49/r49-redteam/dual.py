# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Dual estimate by an independent odd-integer character implementation, retaining collisions."""
from math import isqrt,gcd
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def ch(a,b):
    s=1
    while b>1:
        a%=b
        if not a:return 0
        while not a%2:
            a//=2
            if b%8 in (3,5):s=-s
        if b%4==a%4==3:s=-s
        a,b=b,a
    return s
for a in range(1,11):
    for b in range(1,11):
        total=sum(ch(-a,z)*ch(-b,z) for z in range(1,8*a*b,2))
        if isqrt(a*b)**2!=a*b:
            assert total==0;C['nonprincipal']+=1
        else:assert total>0;C['collisions']+=1
for a,b in [(1,1),(1,2),(7,9)]:
    # n=1 and 7 give the same class in the first list.
    ts=[b*(a*n*n+b) for n in range(1,20)]
    for R in [51,400,1257]:
        for mod in [1,4]:
            P=[p for p in range(R,2*R) if all(p%i for i in range(2,isqrt(p)+1)) and (p-3)%mod==0]
            inner=[sum(F(ch(-t,p),p) for p in P) for t in ts]
            e=[1 if v>=0 else -1 for v in inner]
            s=sum(abs(x) for x in inner)
            table=[[ch(-t,z) for t in ts] for z in range(R+(R%2==0),2*R,2)]
            expanded=0
            for i,t in enumerate(ts):
                for j,u in enumerate(ts):
                    v=sum(row[i]*row[j] for row in table)
                    expanded+=e[i]*e[j]*v
                    if isqrt(t*u)**2!=t*u:assert abs(v)<=8*t*u
            direct=sum(sum(x*y for x,y in zip(row,e))**2 for row in table)
            assert direct==expanded and s*s*R<=2*expanded
            C['dual']+=1
print(C)
