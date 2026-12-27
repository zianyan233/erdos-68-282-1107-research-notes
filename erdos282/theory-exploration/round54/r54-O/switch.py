# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test the extra inverse condition modulo B by small moduli; purely local data."""
from collections import Counter
from math import isqrt
if not __debug__:raise RuntimeError()
from functools import lru_cache
@lru_cache(None)
def permits(p):return any(((4*r*r-r)**2-3)%p==0 for r in range(p))
def small_ok(B):
    for p in range(2,150):
        if B%p:continue
        if not permits(p):return False
    return True
limit=13000000
sieve=bytearray([1])*limit
for j in range(2,isqrt(limit)+1):
    if sieve[j]:sieve[j*j::j]=bytes((limit-1-j*j)//j+1)
def prime(n):return n>1 and sieve[n]
def small_pair(A):
    return all(all(t%p or any((x*x-3)%p==0 for x in range(p)) for p in range(2,150)) for t in (A,A+1))
stats=Counter();ex={}
for e in (0,1):
    for d in range(3 if e else 7,5001,8):
        for v in range(2,d//4+4,2):
            p=d*v+1-2*e;q=2*p+d
            if p<100 or p*d*d>=4*(p-1)*q or 2*(v*q-e+1)>=p*d or (p*q+q*v-e)%3!=1:continue
            if not prime(p) or not prime(q):continue
            T=p*q-5*(v*q-e+1)
            assert T%24 in (20,23)
            stats['mod24']+=1
            if not small_pair(T+2):continue
            stats['pair']+=1
            ok=small_ok(T+3)
            stats['inverse',ok]+=1
            ex.setdefault(ok,(p,q,T))
print(stats,ex)
