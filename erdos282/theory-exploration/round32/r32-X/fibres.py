# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Class-preserving steps not requiring h integral. Test the inverse divisor fibres."""
from math import isqrt
from fractions import Fraction as F
from collections import Counter
def step(R):
    n=isqrt(int(1/R))
    if R*n*n==1:return n,0
    return n+1,R-F(1,(n+1)**2)
def check(R,C):
    n,S=step(R)
    if not S:return
    u=n*n-1/R
    h=F(isqrt(u.numerator),isqrt(u.denominator))
    if h*h!=u:return
    m,W=step(S)
    if not W:return
    c=2*m-2*n*n/h+h
    if not c:C['D']+=1;return
    if c==h:C['collision']+=1;return
    D=S.numerator
    A=(4*D*c).denominator
    B=A*D*(h*h-c*c)
    L=D*m*m-S.denominator
    assert B.denominator==1 and (W.numerator*B**4)%L==0
    assert (4*A*L-B)/(4*A*D*c)==m
    assert (2*m+h-c)*h/2==n*n
    C['regular']+=1
    C['nonintegral']+=int(h.denominator!=1)
C=Counter()
for a in range(1,10):
    for b in range(10,15000):
        check(F(a,b),C)
print('PASS',C)
