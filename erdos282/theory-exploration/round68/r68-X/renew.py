# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact LCM deficit identity and lower bound for the budget of new prime powers."""
from math import gcd,lcm,isqrt
from fractions import Fraction as F
if not __debug__:raise RuntimeError
counts=[0]*7;minnew=None
for q in range(17,2000):
    for a in range(1,q//16+1):
        if gcd(a,q)!=1:continue
        R=F(a,q);L=q
        for j in range(len(counts)):
            n=isqrt((R.denominator-1)//R.numerator)+1
            c=gcd(L,n*n)
            M=lcm(L,n*n)
            assert L%R.denominator==0 and 4*M*c<=(4*L)**2
            assert M*q>=q*(n-1)**2
            R-=F(1,n*n)
            assert not R or M*R.numerator>=R.denominator
            if R:
                assert 4*M>n**3
                k=M//L
                if L<n**2 and (minnew is None or F(k,n)<minnew):minnew=F(k,n)
            L=M;counts[j]+=1
            if not R:break
print('visited',counts,'minimum renewal factor / root in L<n^2 case',float(minnew))
