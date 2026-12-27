# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd,lcm,isqrt
from fractions import Fraction as F
if not __debug__:raise RuntimeError
def choose(R):
    return 1+isqrt((R.denominator-1)//R.numerator)
rows=resc=diff=0
for M in range(10,401):
    for V in range(2,40):
        R=F(V,M*M);n=choose(R)
        if n<5:continue
        R-=F(1,n*n)
        if R<=0:continue
        m=choose(R)
        if R==F(1,m*m):continue
        g=gcd(n,M);s=M//g;t=n//g
        M1=lcm(n,M);S=M1//gcd(M1,m);T=m//gcd(M1,m)
        g0=S//gcd(S,s*t)
        assert g%g0==0 and g//g0==gcd(M,n,m)
        q=g//g0
        x=F(V,(M//q)**2)
        assert choose(x)==n//q
        assert choose(x-F(q*q,n*n))==m//q
        assert lcm(M//q,n//q,m//q)*q==lcm(M,n,m)
        rows+=1;resc+=q>1;diff+=q>1 and S>1
print(rows,resc,diff)
