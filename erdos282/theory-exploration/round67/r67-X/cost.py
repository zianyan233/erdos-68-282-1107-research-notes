# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check exact payment and allocation over the immediately preceding root."""
from fractions import Fraction as F
from math import gcd,lcm,prod
if not __debug__:raise RuntimeError
count=0;failure=0
for D in (3,7,11,21):
    for k in range(1,9):
        for u in range(1,12):
            for v in range(u+1,100):
                if gcd(u,v)>1 or gcd(k*u*v,D)>1:continue
                x=D*k*u;y=D*k*v
                T=F(1,x*x)+F(1,y*y)
                if T>=F(1,(x-1)**2):continue
                B=T.denominator
                assert B==(D*u*v*k)**2//gcd(k*k,u*u+v*v)
                for z in (3,5,8,13):
                    if z>=x or T+F(1,z*z)>=F(1,(z-1)**2):continue
                    C=(T+F(1,z*z)).denominator
                    assert lcm(C,z*z)%((D*u*v)**2)==0
                    assert C%((D*u*v//gcd(D*u*v,z))**2)==0
                    if C%((D*u*v)**2):failure+=1
                    count+=1
print('admissible triples',count,'full backward divisibility failures',failure)
assert 0<failure<count
