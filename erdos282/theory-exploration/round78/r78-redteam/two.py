# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd,lcm
from fractions import Fraction as F
if not __debug__:raise RuntimeError
def sq(n):
    b=1;p=2
    while p*p<=n:
        while not n%(p*p):b*=p;n//=p*p
        p+=1
    return b
count=shared=excess=0
for h in range(2,55):
    for k in range(h+1,95):
        L=lcm(h,k);g=gcd(h,k);u=h//g;v=k//g
        for den in (1,2,3,5,6,7,14,35,65,105,210):
            R=F(1,den)-F(1,h*h)-F(1,k*k)
            if R<=0:continue
            a=R.numerator;B=R.denominator;b=sq(B);c=B//b**2
            assert not L%b and not b%(u*v)
            z=L//b
            assert g%z==0 and (u*u+v*v)%z==0
            assert (a*z*z+c*(u*u+v*v))%L==0
            count+=1;shared+=gcd(b,c)>1;excess+=z>1
assert shared and excess
print('squarefree sums, shared b,c, z>1',count,shared,excess)
# First R77 examples: exact denominator data with varying lambda
rows=0
for r in range(1,6):
    for p in range(r+1,51):
        if gcd(r,p)>1:continue
        Z=p*p+2*r*r;J=Z+r*r
        for l in range(1,80):
            if l*r**5*J%4:continue
            d=gcd(l,Z);lam=l//d
            A=16*(Z//d)**2;B=r**10*p**2*J**2*(p*p+4*r*r)
            e=gcd(A,lam*lam*B)
            assert 16%e==0
            # square classes agree since multiplier is a rational square
            assert F(lam*lam*B//e,16*B//e)==F(lam,4)**2
            rows+=1
print('rescaled denominator identities',rows)
assert F(53,134)*F(1,2)==F(53,268)
assert F(53,27)*(1-F(53,80))==F(53,80)
