# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Relax n^2 and r^2; keep the congruences and the outgoing D price."""
from math import gcd,isqrt
from fractions import Fraction as F
if not __debug__:raise RuntimeError('assertions required')
def divisors(z):
    out=[1];p=2
    while p*p<=z:
        j=0
        while z%p==0:z//=p;j+=1
        if j:out=[x*p**k for x in out for k in range(j+1)]
        p+=1
    if z>1:out+= [x*z for x in out]
    return out
count=notunit=side=0
for s in (1,3,5,7,9):
    for J in range(3,400,4):
        h=J*s**4;A=(h-1)//2;B=A+1;C=A*B
        for t in divisors(C):
            if t*t<=64*h:continue
            for l in range(1,12):
                if C%l or gcd(t,l)>1 or t*t<=64*h*l*l:continue
                H=C*t//l
                if H%2 or (H*H-A*A)%J:continue
                m=H*H-C
                assert m*m%H==0
                y=m*m//H-H//2
                # Direct reduced numerator two subtractions after (m,H).
                R=F(1,m*m-H*H)-F(1,m*m)-F(1,y*y)
                Z=isqrt(R.numerator)
                assert R.numerator==Z*Z
                assert h*h*4<s**24*Z**5
                v,rem=divmod(t*t-4*l*l,J)
                assert not rem and v>4*l*l*s**4
                assert Z*(v*v-16*l**4*s**8)%(t*t)==0
                a=gcd(t,A);b=gcd(t,B)
                assert a*b==t and (A*Z)%a**3==0 and (2*B*Z)%b**3==0
                d=a//gcd(a,Z);e=b//gcd(b,2*Z)
                assert not A%d**3 and not B%e**3 and 2*Z*d*e>=t
                count+=1;notunit+=s>1;side+=min(a,b)>1
assert min(count,notunit,side)>0
print('PASS relaxed congruence skeletons, s>1, both sides nonempty',count,notunit,side)
