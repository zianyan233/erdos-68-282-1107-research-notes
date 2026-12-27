# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent forward greedy check and control for shape-to-direction."""
from fractions import Fraction as F
from math import gcd,lcm,isqrt
if not __debug__:raise RuntimeError
v,prior=1,-1
for j in range(32):
    b=isqrt((v*v+1)//2)
    M=4*v*b*(4*v*v+3)
    R=F(9,M*M//2);r=[]
    for V in (18,2,1):
        assert M*M*R==V
        n=isqrt(R.denominator//R.numerator)
        if R*n*n!=1:n+=1
        assert R*(n-1)**2<1<=R*n*n
        R-=F(1,n*n);r.append(n);M=lcm(M,n)
    assert not R and r[0]//gcd(*r)==4*v*v+3
    prior,v=v,6*v-prior
print('genuine triple directions',j+1)
# Build finite terminal quadruples backwards, no scaling restrictions.
rows=0
for a in range(5,19):
    for b in range(a+1,90):
        for c in range(b+1,380,31):
            d=c*c
            roots=(a,b,c,d)
            R=sum(F(1,i*i) for i in roots)
            M=lcm(*roots)
            pairs=[];lifts=[]
            for i in roots:
                if not R*(i-1)**2<1<=R*i*i:break
                lifts.append(int(M*M*R))
                pairs.append((M//gcd(M,i),i//gcd(M,i)))
                R-=F(1,i*i);M=lcm(M,i)
            else:
                assert R==0
                z=1;ratio=[]
                for s,t in pairs[:-1]:
                    ratio.append(F(z*t,s));z*=t
                ratio.append(F(z,isqrt(lifts[-1])))
                assert [r/ratio[0] for r in ratio]==[F(i,a) for i in roots]
                rows+=1
assert rows
print('quadruple direction recoveries',rows)
