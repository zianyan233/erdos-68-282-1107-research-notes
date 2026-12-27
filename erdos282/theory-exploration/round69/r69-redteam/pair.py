# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test norm signs without assuming V invertible; check error absorption."""
from math import gcd,isqrt
from fractions import Fraction as F
if not __debug__:raise RuntimeError
def mul(a,b,D):
    return (a[0]*b[0]+D*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def term(t,s,D,h,l):
    w=(1,0)
    for _ in range(2*l):w=mul(w,(s,t*h),D)
    return w,(t*t*h*h*D-s*s)**l
rows=nonunit=zeros=0
for D in (2,3,5,7,10,11):
    for t in range(2,16):
        for S in range(2,23):
            for s in range(1,2*t):
                if gcd(t,s)>1 or gcd(S,13)>1:continue
                for l,m,sign in ((1,1,-1),(3,2,-1),(3,2,1),(9,4,1),(27,8,1)):
                    (a,b),U=term(t,s,D,2,l)
                    (c,d),V=term(13,S,D,3,m)
                    J=gcd(s if sign<0 else t,S)
                    A,B=a*V+sign*c*U,b*V+sign*d*U
                    N=A*A-D*B*B
                    assert not A%J and not B%J and not N%(J*J)
                    assert N>0 if sign==1 else N<=0
                    zeros+=N==0;nonunit+=gcd(J,U*V)>1;rows+=1
assert nonunit
print('norm, noninvertible, zero',rows,nonunit,zeros)
# Exact zero case: (3+2 sqrt(2))^2 and ^3 give units with real
# coordinates 17 and 99, each the trace-half of a norm-one square.
# Use t sqrt(D)+s = sqrt(2) (3+2 sqrt(2))^j.
assert term(17,24,2,1,3)[0]==tuple(2*x for x in term(99,140,2,1,2)[0])
for k in range(1,101):
    tau=F(1,10**8*100**k)
    E=100*(k+2)*6**(k+1)*tau
    assert E<F(1,10000) and 5*E<F(1,2)-5*tau
    assert (k+1)*tau<F(1,1000)
    assert 3*E<F(1,4)
print('widths 1..100 and exact resonant control passed')
