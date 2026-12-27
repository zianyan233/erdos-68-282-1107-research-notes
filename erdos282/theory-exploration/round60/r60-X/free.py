# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""The scaled remainder need not be a single inverse square."""
from fractions import Fraction as Q
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
def test(n,m,S):
    Z=(n*m)**2*(S-Q(1,n*n)-Q(1,m*m))
    if n<5 or n>=m or Z<0 or S*(n-1)**2>=1 or (S-Q(1,n*n))*(m-1)**2>=1:return
    A=n*m*S
    w=A.denominator
    F=A*n-m;J=A*F-n;G=A*J-F
    assert F>0 and J>0 and G>0
    assert Z==F*G-J*J and n*J==F*F+Z and m*F==n*n+Z
    assert n==Q(F*F+F*G-J*J,J)
    assert m==(F**3+2*G*F**2+(G*G-2*J*J)*F-G*J*J)/(J*J)
    if w==1:
        c[int(J),int(G)]+=1
        if Z and isqrt(int(Z))**2!=Z:
            c['nonsquare']+=1
    else:c['nonunit']+=1
c=Counter()
for n in range(5,45):
    for m in range(n+1,350):
        a=(m*m+n*n+n*m-1)//(n*m)
        for j in (0,1):test(n,m,Q(a+j,n*m))
        test(n,m,Q(1,n*n)+Q(1,m*m)+Q(1,m**4+7))
print('direct',c);c.clear()
for j in range(1,7):
    for g in range(1,20):
        for f in range(1,1001):
            n,v=divmod(f*f+g*f-j*j,j)
            if v or n<5:continue
            m,v=divmod(n*n+g*f-j*j,f)
            if v or m<=n or (f+g)%j:continue
            test(n,m,Q(f+g,j*n*m))
print('from parameters',c)
