# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent residue sieve checks by direct counts and product expansion."""
from math import prod,gcd
from fractions import Fraction as F
from itertools import combinations
if not __debug__:raise RuntimeError("assertions required")
primes=[2,3,5,7,11]
Q=prod(primes)
rho=prod(1-F(1 if p==2 else 2,p) for p in primes)
for m in range(1,24):
    if gcd(m,Q)>1:continue
    for sign in (-2,2):
        for y in (65,399,1000,Q,3*Q):
            counts=[sum((m*t)*(m*t+sign)%p==0 for p in primes) for t in range(1,y+1)]
            survivor=counts.count(0)
            approx=0
            from math import comb
            for j in range(6):
                hits=sum(comb(c,j) for c in counts)
                main=sum(F(y*prod(1 if p==2 else 2 for p in A),prod(A)) for A in combinations(primes,j))
                err=sum(prod(1 if p==2 else 2 for p in A) for A in combinations(primes,j))
                assert abs(hits-main)<=err
                approx+=(-1)**j*hits
                assert (approx-survivor)*(-1)**j>=0
            assert survivor==approx
            if y%Q==0:assert survivor==rho*y
print('PASS: both translated sides, CRT errors and alternating Bonferroni bounds; density',rho)
# Traps: multiplicity from assigning different witnesses and the short t=1 term.
assert sum(1 for d in (35,55,77) if 385%d==0)==3
# A rough twin pair at n=m. Density rho does not bound the single t=1 count.
m=17
assert gcd(m*(m+2),Q)==1 and 1>rho
assert all(gcd(n*(n+1),Q)>1 for n in range(1,Q+1))
print('PASS: duplicate lcm coverage, short-cofactor control and odd-shift obstruction')
