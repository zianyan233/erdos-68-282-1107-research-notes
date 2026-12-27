# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Recheck the simultaneous budget using raw recursion, not a floating power test."""
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
cnt=Counter()
for q in range(17,420):
    for a in range(1,(q-1)//16+1):
        if gcd(a,q)>1:continue
        B=q;P=a;R=[]
        for t in range(6):
            n=isqrt((B-1)//P)+1
            assert n>=5 and (n-1)**2*P<B<=n*n*P
            R.append(n)
            if t==0:
                u=a*n*n-q
                assert u<2*a*n
            if t==1:
                d=P*n*n-B
                assert u*(R[0]**2+n*n)==a*R[0]**4+d
                if not d:cnt['two']+=1
            if t>=2:
                assert d>0
                if t==2:
                    cost=a**4*u**2*d**2
                    P3=P*n*n-B
                    if not P3:cnt['three']+=1
                    assert n**4*cost<=(4*q)**8
                else:
                    assert P3>0
                    cost=a**8*u**4*d*d*P3
                    power=2**(t-1)
                    assert n**16*cost**power<=(4*q)**(16*power)
                cnt[t]+=1
            P,B=P*n*n-B,B*n*n
            if not P:break
print(cnt)
assert min(cnt[i] for i in range(2,6))>0
