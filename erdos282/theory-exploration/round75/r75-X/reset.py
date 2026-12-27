# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd,isqrt,prod
from fractions import Fraction
if not __debug__:raise RuntimeError
def minimal(r):
    b=r.denominator;w=1
    p=2
    while p*p<=b:
        while b%(p*p)==0:w*=p;b//=p*p
        p+=1
    return w*b
rows=high=non=0
for n in range(3,65):
    for N in range(n+1,460):
        R=Fraction(1,n*n)+Fraction(1,N*N)
        if R*(n-1)**2>=1:continue
        for q in range(1,15):
            omega=R*q*q;W=minimal(omega);V=int(W*W*omega)
            g=gcd(q*W,n);S=q*W//g
            k=n*S//N
            d=gcd(k,S)
            assert d and q%d==0 and (g*q)%k==0
            rows+=1;high+=V>n
            if (n*q-1)**2*V>=(q*q*W)**2:
                assert g**4*q**3>=n*V
                non+=1
print('rows, V>n, non-tiny',rows,high,non)
