# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Unit inputs: examine integral square targets just above/below the two-root norm."""
from math import isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
counter=Counter();examples={}
for n in range(3,1250):
    for u in range(1,2*n-1):
        x=n**4-n*n*u
        m=isqrt(x//u)+1
        if u*(m-1)**2==x:continue
        P=n*n+m*m
        Y=isqrt(P);Y+=P>Y*Y+Y
        s=Y*Y-P
        if abs(s)>n//5:continue
        k=Y-m
        if k==0:continue
        d=4*k*k-u
        D2=u*P-n**4
        assert D2==4*k*(k*k+s)*Y-d*Y*Y-(k*k+s)**2-u*s
        if s==0:
            assert (d==0 and k==1) or (d==1 and k>=2)
            assert isqrt(D2)**2!=D2
        if d==2:
            j=n-2*k*k
            assert 0<=j<s and (j*j+s)%k==0 and k<=s*s+s
        if d==0:
            assert s<k*(2-k)
        if isqrt(D2)**2==D2:
            assert d!=1
            assert s!=0
            counter['return',d]+=1
            examples.setdefault(('return',d),(n,m,k,s))
        counter['band',d]+=1
        examples.setdefault(('band',d),(n,m,k,s))
print('PASS finite band',sorted(counter.items()))
print('examples n,m,k,s',sorted(examples.items()))
