# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact worst-case rational arithmetic for margins in §§3-5."""
from fractions import Fraction as Q
from math import gcd
if not __debug__:raise RuntimeError("assertions required")
R=Q(149,100)
assert 1+R-2-Q(2,25)>Q(40,100)
assert 2-Q(2,1)/Q(301,100)<Q(135,100)
assert Q(401,100)*Q(51,100)-1<Q(11,10)
assert Q(11,10)*(1-Q(100,135))<Q(2,5)
assert Q(2,5)*R**5>Q(401,100)/R
N=1024
m=(N+1)**2
eps=Q(1,10**20)
rho=Q(1,10**15)
assert 2*N*48<100000
assert Q(401,100)*Q(501,100)<48
e=18*N*eps+2*N*rho+Q(1,10**12)
a=Q(24*N,m-1)-Q(1,25)+e
b=-(Q(1,25)-12*N*eps)/(m-1)+e
assert a<-Q(1,10**9) and b<-Q(1,10**9)
assert 15*m+24*N*m<R**200/10**12
print('PASS: propagation, total weight, late L>=10^12 log budgets (onset also subject to EF):',a,b)
# Once errors are removed the reduced denominator is at most 4.
pairs={(l,k) for k in range(1,5) for l in range(1,k+3)
       if gcd(l,k)==1 and 2*k-gcd(2,l)<=l<=k+gcd(2,l)}
assert pairs=={(1,1),(2,1),(3,2),(4,3)}
print('PASS: surviving Lucas ratios',sorted(pairs))
