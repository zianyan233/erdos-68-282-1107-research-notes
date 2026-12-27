# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Start with B/n of small rational height. Test the two complementary divisor parametrizations."""
from math import gcd,isqrt
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for V in range(1,6):
    for a in range(1,5):
        for U in range(1,min(10,2*a*V)):
            if gcd(U,a*V)>1:continue
            for k in range(12,281):
                if gcd(a,k)>1:continue
                n=V*k;B=U*k;A=a*V*V;z=A*k-U
                b=k*z
                R=F(a,b);S=R-F(1,n*n)
                assert (n-1)**2<1/R<n*n and S==F(U,n*n*z)
                m=isqrt(int(1/S))
                if S*m*m!=1:m+=1
                W=S-F(1,m*m);L=S.numerator*m*m-S.denominator
                u=gcd(m,k);v=gcd(m,z)
                assert L<=W.numerator*(V*u*v)**4
                j=k//u
                assert F(1,S*u*u)==F(V*V*j*j*(A*u*j-U),U)
                j=z//v
                assert (j*v+U)%A==0
                assert F(1,S*v*v)==F(V*V*(j*v+U)**2*j,A*A*U*v)
                C['heads']+=1
                C['second zero']+=int(W==0)
                C['large k gcd']+=int(u*u>=k)
                C['large z gcd']+=int(v*v>=z)
print(C)
