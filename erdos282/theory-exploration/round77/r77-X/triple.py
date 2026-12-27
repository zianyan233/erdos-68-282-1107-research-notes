# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import gcd,isqrt
if not __debug__:raise RuntimeError
def check(p,r,l):
    Z=p*p+2*r*r
    n=F(l*r**5*(Z+r*r),4);m=F(l*r**3*(Z+2*r*r)*(Z-r*r),8)
    N=F(l*p*(Z+2*r*r)*(Z-r*r)*(Z+r*r),16)
    if any(i.denominator!=1 for i in (n,m,N)):return False
    R=1/n**2+1/m**2+1/N**2
    assert R==F(16*Z*Z,l*l*r**10*(Z+r*r)**2*p*p*(p*p+4*r*r))
    y=F(p,r);z=y*y+2
    assert n*n*R==z*z/(z*z-4)
    assert (R-1/n**2)*m**2==1+F(4,(z+1)**2*(z-2))
    if (n-1)**2*R>=1:return False
    assert (m-1)**2*(R-1/n**2)<1
    return True
for p in range(2,602,6):
    Z=p*p+2
    assert check(p,1,2*Z//3)
print('100 sharp-scale examples')
for r in range(1,5):
    p=8*r**5+1
    assert check(p,r,16)
    print('mixed denominator',p,r)
