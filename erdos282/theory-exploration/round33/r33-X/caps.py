# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Rational h=U/V and n^2/h=W/T both in lowest terms: a=V^2, a'=T^2.
Parameterize the grid for the offset c without charging an independent denominator."""
from math import gcd,isqrt
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for V in range(1,10):
    for U in range(1,10*V+1):
        if gcd(U,V)>1:continue
        h=F(U,V)
        for n in range(52,192):
            r=1/(n*n-h*h)
            s=r-F(1,n*n)
            m=isqrt(s.denominator//s.numerator)+1
            T=U//gcd(U,n*n)
            c=2*m-2*n*n/h+h
            assert r.numerator==V*V and s.numerator==T*T
            assert not (c-h).denominator>T
            assert (c-h).denominator==T//gcd(T,2)
            assert gcd(V,T)==1
            assert c.denominator==V*T//gcd(T,2)
            assert 0<c-h+2*m+2*n*n/h
            C['cases']+=1
            C['negative']+=int(c<0)
            C['nontrivial']+=int(V>1 and T>1)
print('PASS',C)
