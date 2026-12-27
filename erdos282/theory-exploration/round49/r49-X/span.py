# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check parity projections onto all private prime coordinates for one-deletion families."""
from math import isqrt,gcd
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def ordp(n,p):
    assert n
    z=0
    while n%p==0:z+=1;n//=p
    return z
ps=[p for p in range(3,500,2) if all(p%i for i in range(2,isqrt(p)+1))]
for q in [73,127,185,257]:
    for a in range(1,16*q//25):
        if gcd(a,q)>1:continue
        s=[F(a,q)];ns=[]
        while len(ns)<6 and s[-1]:
            x=s[-1]
            n=max(1+isqrt((x.denominator-1)//x.numerator),1+(ns[-1] if ns else 0))
            if n>q**3:break
            ns.append(n)
            s.append(x-F(1,n*n))
        if not s[-1]:continue
        for p in ps:
            if q%p==0 or any(n%p==0 for n in ns):continue
            orders=[ordp(x.numerator,p) for x in s]
            if sum(orders)!=1:continue
            i=orders.index(1)
            for j,x in enumerate(s):
                sign=pow(x.numerator*x.denominator,(p-1)//2,p)
                if i==j+1:
                    assert sign==1
                    C['forced exception']+=1
                if sign==1:continue
                C['rows']+=1
                for n in [p,2*p,3*p+1,*ns]:
                    z=x-F(1,n*n)
                    assert z and ordp(z.numerator,p)-ordp(z.denominator,p)==-2*ordp(n,p)
                    C['parity']+=1
assert min(C.values())>0
print(C)
