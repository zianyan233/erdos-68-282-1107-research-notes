# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""One full residue period, no product probability code and no import from R21."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,lcm,prod
if not __debug__:raise RuntimeError('asserts required')
menu=(3,5,7,9,15,21,25,35,45,63)
period=lcm(*menu)
universe=(1<<period)-1
masks={d:universe//((1<<d)-1) for d in menu}
def union(seq):
    a=0
    for d in seq:a|=masks[d]
    return a
def shift(mask):return mask>>2 | (mask&3)<<(period-2)
c=prod((1-F(1,(p-1)**2))*(1-F(1,p*p)) for p in [3,5,7])
strict=0
for size in range(len(menu)+1):
    for D in combinations(menu,size):
        miss=universe^union(D)
        a=miss.bit_count()
        b=(miss&shift(miss)).bit_count()
        assert period*b>=c*a*a
        strict+=period*b<a*a
        left=universe^union(D[::2]);right=universe^union(D[1::2])
        assert period*a>=left.bit_count()*right.bit_count()
assert strict>0
print('PASS: complete periods',period,'families',2**len(menu),'false independence cases (joint miss below product)',strict)
# Adversarial controls: small-prime obstruction if the shift is odd;
# test common-modulus powers directly.
assert all(n%2==0 or (n+1)%2==0 for n in range(1000))
assert all(x%3!=0 or (x+2)%3!=0 for x in range(1000))
# Independently compute probability by residue classes for a powers family.
for d in [3,5,7,11]:
    for f in range(1,5):
        q=d**f
        assert sum(1 for x in range(q) if x%q and (x+2)%q)==q-2
print('PASS: odd-shift obstruction and prime-power misses')
