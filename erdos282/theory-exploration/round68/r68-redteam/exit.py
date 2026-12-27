# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Verify short/shifted exit logic, the 3 trigger and constants by direct checks."""
from fractions import Fraction as Q
from math import gcd
if not __debug__:raise RuntimeError
# At a multiple T=7 modulo 15, ban any landing divisible by a prime P|T.
cases=0
for P in (13,17,19,23,29,37,41,43,47):
    T=next(t for t in range(301,2000) if t%P==0 and t%15==7)
    crossings=[(x,x+d) for x in range(T-3,T) for d in (1,3) if x+d>=T and x%P and (x+d)%P and gcd(x,x+d)==1]
    assert crossings==[(T-2,T+1)]
    prev=[k for k in range(-1,4,2) if any((k*i*i-3)%5==0 for i in range(5))]
    assert prev==[3]
    for b in range(3):
        for x in (T-5,T-2):
            b=b*(b+x+3)*pow(x,-1,3)%3
        assert b==0
        cases+=1
print('trigger classes',cases)
# At a cut all three y exponents in log H, after the 3 and small factor discount.
assert Q(46,100)-Q(5,100)>Q(40,100)
assert 2*Q(46,100)<Q(94,100)
assert 3*Q(40,100)>1
# Check independent computation of shifted adjacent levels.
n=0
for p,q in ((5,13),(7,29),(13,17),(23,37),(37,43)):
    for A in range(1,6*p*q,3):
        x=next(h for h in range(A+1,A+3*p*q+1) if h%p==0 and (h+1)%q==0 and h%3==1)
        for d in (1,3):
            for a in range(x-d,x):
                assert not (gcd(a,a+d)==1 and gcd(a+d,p*q)==1)
        n+=1
print('shifted cuts',n)
