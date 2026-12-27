# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import gcd,isqrt,lcm
def split(b):
    d=1;z=1;p=2
    while p*p<=b:
        k=0
        while b%p==0:b//=p;k+=1
        d*=p**(k%2);z*=p**(k//2)
        p+=1
    return d*b,z
total=full=partial=0
for b in range(21,750):
    D,U=split(b)
    for a in range(1,b//10+1):
        if gcd(a,b)>1:continue
        n=1+isqrt(b//a)
        if a*(n-1)**2==b:continue
        R=F(a,b)-F(1,n*n)
        d=gcd(b,n*n);k=lcm(b,n*n)//R.denominator;e=d//k
        c,z=split(d)
        assert k*e==d and e%c==0 and U%z==0 and n%(c*z)==0
        t=n//(c*z)
        assert e*(a*c*c*t*t-D*(U//z)**2)==R.numerator*c*c*z*z
        assert R.denominator==D*(U//z)**2*t*t*e
        total+=1;full+=d==k>1;partial+=1<k<d
print(total,full,partial)
