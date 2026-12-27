# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check CRT pair mass and the discarded third-slot bound on short intervals."""
from itertools import permutations, product
from math import prod
if not __debug__: raise RuntimeError()
def count(start,G,primes,slots):
    D=3*prod(primes)
    r=sum(j*(D//p)*pow(D//p,-1,p) for p,j in zip(primes,slots))%D
    return (start+G-r)//D-(start-r)//D
def test(start,G,P,m):
    A=tuple(range(1,m-2,3));B=tuple(range(2,m-2,3))
    assert max(A+B)<min(P) and prod(P)>G
    tot=bad=unique=trips=multi=0
    for y in range(start+3-start%3,start+G+1,3):
        a=sum(y%p in A for p in P)
        b=sum(y%p in B for p in P)
        z=a*b
        tot+=z
        if a+b==2: unique+=z
        if a+b>2: bad+=z
        trips+=z*(a+b-2)
        multi+=int(z>0 and a+b>=4)
    assert tot==unique+bad and bad<=trips
    assert tot==sum(count(start,G,p,j) for p in permutations(P,2) for j in product(A,B))
    assert trips==sum(count(start,G,p,j) for p in permutations(P,3) for j in product(A,B,A+B))
    print('G,m,pair,isolated,bad,triple,4+ levels:',G,m,tot,unique,bad,trips,multi)
    return multi
assert sum(test(s,x**3,P,m) for s in (0,10**30+101) for x,P,m in
           [(17,(17,19,23,29),12),(47,(47,53,59,61,67),9),(89,(89,97,101,103),12)])>0
