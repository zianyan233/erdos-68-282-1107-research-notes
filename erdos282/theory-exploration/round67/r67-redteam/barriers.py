# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Directly search obstruction levels and test reuse of a height at different times."""
from math import gcd
from itertools import combinations
if not __debug__:raise RuntimeError
def barrier(p,q):
    for h in range(1,p*q+1):
        if h%3 not in (1,2):continue
        if h%p==0 and (h+h%3)%q==0 or h%q==0 and (h+h%3)%p==0:return h
    raise AssertionError((p,q))
primes=[13,17,19,23,29,41,53,67,101,137]
for p,q in combinations(primes,2):
    h=barrier(p,q)
    assert h>=q-2
    for z in (h,h+3*p*q):
        for v in (1,3):
            for a in range(z-v,z):
                assert gcd(a+v,p*q)>1 or gcd(a,a+v)>1
    for x in range(p*q,6*p*q+5):
        y=(2*x-1)//(p*p)
        assert sum(y<h+k*3*p*q<=x for k in range(3))*8*p*q>=x
print('independent pairs',len(list(combinations(primes,2))))
# Stress test only the injection, not the greedy recurrence.
A=[3,26,39,116,31,75,93,155,20,243,33,124,2]
keys=set();levels=set();reused=0
for j,(x,y) in enumerate(zip(A,A[1:])):
    if x<=y:continue
    for h in range(max(4,y+1),x+1):
        k=max(k for k in range(j) if A[k]<h<=A[k+1])
        assert (k,h) not in keys
        keys.add((k,h));reused+=h in levels;levels.add(h)
assert reused and len(keys)<=sum(max(0,b-a) for a,b in zip(A,A[1:]))
print('repeated heights',reused,'distinct time-level pairs',len(keys))
