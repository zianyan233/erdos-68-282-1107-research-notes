# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Obstruction at one moving prime for each proposed reset word."""
from math import gcd
if not __debug__:raise RuntimeError
for p,H,x,y,g in [(71,67,50,13,1),(41,193,98,85,3)]:
    # After the last p-divisible input, allow *any* denominator.
    first=max([4]+[k+3 for k in range(4,H,3) if k%p==0])
    states=set(range(p))
    word=[(k,k+3,1) for k in range(first,H,3)]+[(H,x,g),(x,y,1),(y,2,9*g*g)]
    for a,z,c in word+[(k,k+1,1) for k in range(2,p)]:
        assert gcd(a*c,p)==1
        states={b*(b+c*z)*pow(a*c,-1,p)%p for b in states}
        if z==2:print('reset',H,'first',first,'2 residues',sorted(states))
    print('p',p,'at height p',sorted(states))
    assert p-1 not in states
