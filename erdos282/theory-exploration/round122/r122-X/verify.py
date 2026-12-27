# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import isqrt

def ceiling(S):
    k=isqrt(S.denominator//S.numerator)
    assert S*k*k<1
    return k+1
for t in range(3,1200,6):
    X=t*t
    R=F(4,9)/(X*(X-F(5,3)))
    n=(3*X-1)//2
    m=t*(9*X-11)//6
    assert n==ceiling(R)
    R-=F(1,n*n)
    assert m==ceiling(R)
    R-=F(1,m*m)
    assert 1/R==F(81,32)**2*X*(X-F(5,3))*(X-F(1,3))**2*(X-F(11,9))**2
    Q=1296*X**3-3096*X**2+1758*X-115
    assert Q%2 and (t<100 or ceiling(R)==Q//512+1)
print('200 exact starting values')

