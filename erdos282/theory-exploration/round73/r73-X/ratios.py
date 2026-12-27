# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Recover squared root ratios from scale-free x/n, using exact rational squares."""
from fractions import Fraction as F
from math import gcd,isqrt,lcm
if not __debug__:raise RuntimeError
rows=edges=0
for M0 in range(35,250):
    for V in range(2,27):
        M=M0;R=F(V,M*M);roots=[];a=[]
        for i in range(6):
            n=1+isqrt((R.denominator-1)//R.numerator)
            roots.append(n)
            a.append(1/(n*n*R))
            R-=F(1,n*n);M=lcm(M,n)
            if not R:break
        if len(a)<4:continue
        prod=F(1)
        for j in range(len(a)-1):
            ratio=a[j]/((1-a[j])*a[j+1])
            assert ratio==F(roots[j+1],roots[j])**2
            prod*=ratio;edges+=1
        assert prod==F(roots[-1],roots[0])**2
        rows+=1
print('words, exact links',rows,edges)
