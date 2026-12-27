# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as Q
if not __debug__:raise RuntimeError
# For consecutive main primes p<q write X=log p. Assume log q <=2.2X
# and K < .1X. The cost bound for two specified powers uses
# min(3 Lp,3 Lq) <= log p + log q + K.
for x in range(18,23):
    y=Q(x,10)
    assert 3*min(Q(3,2),y)>1+y+Q(1,10)
    assert 2*(2-Q(1,10))-Q(1,10)>y
    print('ratio',y,'upgrade and extra middle slot excluded')
