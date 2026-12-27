# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Generate strict two-step rational starts by specifying D=hH."""
from fractions import Fraction as F
from collections import Counter
from math import gcd,isqrt,lcm
if not __debug__:raise RuntimeError()
C=Counter()
for n in range(6,60):
    for m in range(isqrt(n**3//2)+1,3*n*n,2*n+1):
        for q in (1,2,3):
            for j in (1,n,isqrt(n**4//m)):
                D=F(j,q)
                h2=(D*D+n**4)/(m*m+n*n)
                if h2>=2*n-1 or D*D>=(2*m-1)*h2:continue
                R=1/(n*n-h2)
                S=R-F(1,n*n)
                T=S-F(1,m*m)
                assert T/R==(D/(n*m))**2 and T>0
                a=(m*D+n**3)/(m*m+n*n)
                b=(m*n*n-n*D)/(m*m+n*n)
                assert a*a+b*b==h2 and a*m-b*n==D and a*n+b*m==n*n
                M=lcm(a.denominator,b.denominator)
                c=gcd(n,m)
                # denominators after the primitive split use only split primes or numerator primes
                u=M
                for v in (2,R.numerator,D.denominator,c):
                    while (g:=gcd(u,v))>1:u//=g
                assert gcd(u,n*m)==1 and (m*m+n*n)%u==0
                C['skip']+=1
                if isqrt(h2.numerator)**2!=h2.numerator or isqrt(h2.denominator)**2!=h2.denominator:C['switch']+=1
print('PASS',sorted(C.items()))
