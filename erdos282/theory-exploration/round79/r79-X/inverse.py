# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import gcd,lcm
if not __debug__:raise RuntimeError
def b(x):
    n=x.denominator;t=1;p=2
    while p*p<=n:
        while n%(p*p)==0:t*=p;n//=p*p
        p+=1
    return t
count=extra=0
for h in range(1,42):
    for k in range(h+1,74):
        g=gcd(h,k);u=h//g;v=k//g;L=lcm(h,k)
        pair=F(1,h*h)+F(1,k*k)
        for w in (0,1,5,12,36,72,125,180,625,882):
            R=F(1,w) if w else F(0)
            t=b(R+pair);B=b(R);D=lcm(t,B)
            assert D%(u*v)==0 and D*(u*u+v*v)%L==0
            e=B//gcd(B,L);z=L//gcd(B,L)
            assert t%e==0
            a=R.numerator;c=R.denominator//B**2
            S=a*z*z+c*e*e*(u*u+v*v)
            assert t*S%L==0
            extra+=e>1;count+=1
print('inverse rows; nontrivial missing part',count,extra)
