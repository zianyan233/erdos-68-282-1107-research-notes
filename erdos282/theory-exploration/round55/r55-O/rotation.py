# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test translation signs and availability on true prime pairs, not orbit examples."""
from collections import Counter
from math import isqrt
if not __debug__:raise RuntimeError()
def prime(p):return all(p%i for i in range(2,isqrt(p)+1))
C=Counter()
for p in (503,1009,2039,4001):
    assert prime(p)
    for q in range(2*p+1,6*p,2):
        if not prime(q):continue
        M=p*q
        X=p*(-pow(p,-1,q)%q)
        X+=M*((1-X)*M%3)
        Z=min(X,3*M-1-X);e=int(Z==X)
        assert Z%3==1
        v=(Z-M+e)//q
        assert q*v==Z-M+e and (q*v-2*e+1)%p==0
        if min(Z,3*M-2-2*Z)<=2*p*p:continue
        C['short pass']+=1
        hits=0
        for d in range(45,91):
            if d%3!=(2 if v>0 else 1):continue
            k=-d if v>0 else d
            z=(p+k*v)%(3*p)
            if not p<12*z<3*p:continue
            T=q*z-d*(1-e if v>0 else e)
            assert T%3==d%3 and T*(T+d)%M==0 and p<T<T+d+3<2*p*p
            hits+=1
        C['zero' if not hits else 'hit']+=1
print(C)
