# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check the two-step divisor identity and exceptional transition by subtraction."""
from math import gcd,isqrt
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
def root(x):
    z=isqrt(x.denominator//x.numerator)
    return z+(z*z*x!=1)
count=Counter()
for n in range(5,155):
    for q in range(1,7):
        for p in range(1,1+isqrt(q*q*(2*n-2))):
            if gcd(p,q)>1:continue
            h=F(p,q)
            R=1/(n*n-h*h)
            S=R-F(1,n*n)
            m=root(S)
            T=S-F(1,m*m)
            if not T:continue
            c=2*m-2*n*n/h+h
            D=S.numerator
            L=D*m*m-S.denominator
            assert L==D*(c*m+(h*h-c*c)/4)
            assert T.numerator==L//gcd(L,m**4)
            A=(4*D*c).denominator
            B=A*D*(h*h-c*c)
            assert B.denominator==1 and (T.numerator*B**4)%L==0
            count['rows']+=1
            if c==h:
                assert m==n*n/h and L==D*n*n
                r=root(T)
                j=2*r-2*F(m*m,n)+n
                K=r*r-1/T
                assert 4*h*h*K==4*j*n**3+h*h*(n-j)**2
                count['equal']+=1
                if j==h:
                    assert 4*h*K==(n+h)*(4*n*n-3*n*h+h*h)
                    count['resonant']+=1
                elif j==0:count['D next']+=1
                else:count['other']+=1
assert min(count[k] for k in ('equal','resonant','D next','other'))>0
print('PASS',sorted(count.items()))
