# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""A single cancellation can erase an arbitrary prescribed squarefree odd D.
Choose g=D^2, y=2, x>g odd coprime to D, d=D*m odd with m a D-unit.
Then b=x*d-2g, and b'=b*d/g=m*(x*m-2D)."""
from math import gcd,prod
if not __debug__:raise RuntimeError
for primes in ((5,7),(5,7,11),(7,11,13,17,19,23)):
    D=prod(primes);g=D*D
    for h in (1,2,3):
        x=2*h*g+1
        m=2*h*D+1;d=D*m;b=x*d-2*g
        assert gcd(x,b)==1 and b%2
        assert (b//x+1)|1==d
        assert gcd(x*d-b,b*d)==g
        B=b*d//g
        assert (x*d-b)//g==2 and gcd(D,B)==1 and gcd(D,b)==D
    print('lost at once',primes,'g',g)
