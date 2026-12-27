# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import gcd,lcm,isqrt
if not __debug__:raise RuntimeError
v,b=1,1
for j in range(24):
    assert v*v-2*b*b==-1 and v%3
    t=2*v*v+1
    n=t*(2*t+1)//3
    m=t*(2*t-1)*(t+1)//3
    N=v*(2*t+1)*m
    M=4*v*b*(2*t+1)
    R=F(18,M*M)
    assert R.numerator==9 and R.denominator*2==M*M
    prim=gcd(n,m,N)
    assert n*3//t==2*t+1
    for r,V in zip((n,m,N),(18,2,1)):
        assert M*M*R==V and 1+isqrt((R.denominator-1)//R.numerator)==r
        R-=F(1,r*r);M=lcm(M,r)
    assert not R
    if j<3:print(j,n,m,N,prim,n//prim)
    v,b=3*v+4*b,2*v+3*b
print('triples 24, last primitive first-root bits',(n//prim).bit_length())
