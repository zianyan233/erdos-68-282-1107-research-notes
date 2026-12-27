# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Fixed-width prime inventory: shifted gains in between complete erasures."""
from fractions import Fraction as F
if not __debug__:raise RuntimeError()
for x in (19,31,101,1009):
    r=F(2,x*x)
    for k in (3,4,7,19):
        # Start halfway down the main inverse scale. One payment per prime below.
        y=F(x,2)/r**(k-2)
        for j in range(k-2):
            y=r*y+12
        assert y<=F(x,2)+12/(1-r)
        print('X',x,'k',k,'height before two remain (idealized)',round(float(y),6))
    # If g erases both final primes simultaneously, can we stop midway?
    assert F(2,x**4)*(x**3+12*x*x)<1
