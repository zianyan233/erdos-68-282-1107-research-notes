# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Greedy finite avoidance with growing small-prime exclusions; test regular secants."""
from math import prod,gcd
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError()
def primes(B):return [p for p in range(2,B+1) if all(p%d for d in range(2,p))]
N=9;K=[0]
# Test prime-root restrictions through fixed increasing W. Larger primes
# are represented by a finite family of test periods with distinct roots.
for b in range(1,N):
    W=20+3*b;L=1;D=0
    offsets={-a+s for a in K for s in (-1,1)}
    assert len(offsets)==2*b
    for p in primes(W):
        good=[r for r in range(p) if all((r+v)%p for v in offsets)]
        if p<=2*N:assert 0 in good
        assert good
        D+=((good[0]-D)*pow(L,-1,p)%p)*L
        L*=p
    large=[p for p in primes(500) if p>W and len({v%p for v in offsets})==2*b][:3]
    assert len(large)==3
    periods=[large[0],large[1]*large[2],large[2]**2]
    k=2+K[-1]//L
    while any((L*k+D+v)%d==0 for d,v in product(periods,offsets)):k+=1
    x=L*k+D
    assert x>K[-1]+2 and x%prod(primes(2*N))==0
    assert all(gcd(x+v,L)==1 for v in offsets)
    K.append(x)
print('PASS shifts',len(K),'signed differences',N*(N-1))
cases=[([8,13,8,11,16,13,16,11],11,2),([34,25,34,19,20,29,20,19],19,2),
       ([34,29,16,19,32,29,26,23],19,1),([30,23,24,25,36,23,30,37],37,1),
       ([40,27,32,37,24,35,36,37],37,2)]
for A,p,e in cases:
    def lap(x,k):
        for a,c in zip(A,A[1:]+A[:1]):
            if not x%p or not (2*x+c)%p:return None
            x*=x+c
            if a%p==0:
                if x%p:return None
                k-=1;x//=p
            else:x=x*pow(a,-1,p**k)%p**k
        return x%p**k
    valid=0
    for t in range(p**(e+1)):
        y=lap(t,e+1)
        if not y:continue
        valid+=1
        for b in (1,2,p-1):
            for k in (e+1,2*e+1,4*e+2):
                diff=lap(t+b*p**k,k+1)-lap(t,k+1)
                assert diff%p**(k-e)==0 and diff%p**(k-e+1)
    assert valid
    print('PASS secants',p,e,valid)
