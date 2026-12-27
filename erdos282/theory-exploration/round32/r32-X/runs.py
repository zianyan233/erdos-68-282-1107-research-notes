# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Symbolic generation and inverse valuation test for consecutive strict halvings."""
from math import isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
def direct(n,h):
    a=n*n-h*h
    assert (n-1)**2<a<n*n
    b=n*n*a
    m=isqrt(b//(h*h))+1
    assert h*h*(m-1)**2<b<h*h*m*m
    assert 2*m*h==2*n*n-h*h
    assert b==h*h*(m*m-(h//2)**2)
    return m,h//2
C=Counter()
for J in range(1,9):
    X=4**J
    for n in range(X,2*X,2**J):
        a,b=n,2**J
        for t in range(J):
            assert b%2==0 and a%b==0
            a,b=direct(a,b)
        assert b==1
        C['unit starts']+=1
        C['steps']+=J
for h in range(2,52,2):
    for n in range(h*h//2+2,h*h+500):
        a,b=n,h;j=0
        while b%2==0 and a*a%b==0:
            a,b=direct(a,b);j+=1
            assert not (n%2**j or h%2**j)
        C[j]+=1
print('PASS',C)
