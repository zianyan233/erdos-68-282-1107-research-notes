# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd
if not __debug__:raise RuntimeError
for h,A,B,P in ((-5,166,103,25949),(5,194,101,13499),(-6,221,128,5393),(6,263,134,49571)):
    C=B+3;D=C+3
    b=A*P-B;Q=(b*P+C)//(3*B)
    d=(b*P*3*Q+D)//C
    assert d*C-b*P*3*Q==D
    assert (h*P+1)%C==(3*Q+1)%C==0
    # Test the next rise to D+3; not a primality assumption.
    E=(b*P*3*Q*d)
    z=(E//D+1)|1
    drop=D-(D*z-E)//gcd(E*z,D*z-E)
    print(h,'third choice mod 3',d%3,'next drop',drop)
