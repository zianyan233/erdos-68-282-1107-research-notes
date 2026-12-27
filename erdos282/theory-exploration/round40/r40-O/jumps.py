# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Rare jumps versus payments. Abstract cost test, not a realization."""
from itertools import product
from collections import Counter
from math import prod
if not __debug__:raise RuntimeError()
C=Counter()
for X in (41,101,1009):
    for k in range(2,10):
        for pattern in product(range(3),repeat=k-1):
            # One full payment at a time until a singleton, track L rises >3 in each period.
            # Work backwards. If no large rise occurs before a payment from a pair,
            # a local first-loss version of (G8) should force the initial height >= X.
            Y=2
            for L in reversed(pattern):
                # For the paying p use 3ps<=6p^2, then p^2>=X^2 if the net coefficient is positive.
                gain_units=6*(2**(L+1)-1)
                Y=max(X if L==0 else 2, ((Y-2*gain_units)*X**2)//(2**(L+1))+1)
            p=sum(pattern)
            C['models']+=1
            if Y<X:C['low']+=1
            # Candidate: each exceptional rise can free one extra clustered prime.
            if k-2>=p:
                assert Y*2**(k-2+p)>=(X-26)*X**(2*(k-2-p))
print(C)
