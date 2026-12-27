# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import gcd

def p(x):return (x*x-1)/(2*x)
def q(x):return (x*x+1)/(2*x)

ct=0
for r in range(2,50):
    for s in range(1,r):
        if gcd(r,s)>1:continue
        x=F(r,s)
        for t in range(2,28):
            if x==t:continue
            y=(x*t-1)/abs(t-x)
            z=(t*t+1)*q(x)-2*t+1
            assert (t*t-1)*p(x)*q(y)==(z-1)*p(y)
            if z.denominator==1:
                assert (t*t+1)%(r*s)==0
                d=s*t-r
                assert (d*d+s*s)%r==0
                ct+=1
print('integral second squares-or-candidates:',ct)

