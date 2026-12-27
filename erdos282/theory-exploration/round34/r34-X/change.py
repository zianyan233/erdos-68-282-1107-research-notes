# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Genuinely changing square class: inputs with small defect, no long horizon."""
from fractions import Fraction as F
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for n in range(8,180):
    for a in range(1,7):
        for B in range(1,41):
            if gcd(a,B)>1 or isqrt(a*B)**2==a*B or B>=(2*n-1)*a:continue
            b=a*n*n-B
            R=F(a,b);S=R-F(1,n*n)
            m=isqrt(int(1/S))+1
            if S*(m-1)**2==1:continue
            W=S-F(1,m*m)
            L=S.numerator*m*m-S.denominator
            g1=gcd(n,m);g2=gcd(b,m)
            assert L==W.numerator*gcd(L,m**4)
            assert S.denominator==n*n*b//gcd(B,n**4)
            assert L<=W.numerator*g1**8*g2**4
            # certified upper bound for the two large-divisor rotations
            for d,j,t,u in [(g1,n*n//g1,a,B),(g2,b//g2,1,a*B)]:
                assert d*j in (n*n,b)
                if d==g1 and j==n*n//g1:assert j%n==0
                v=m//d
                assert (t*j*j-u*v*v)**2*d*d <= u*u*(2*v+4*B+2)**2*(2*B+2)**2
            C['total']+=1
            if S.numerator<=10 and W.numerator<=10:C['small']+=1
print(C)
