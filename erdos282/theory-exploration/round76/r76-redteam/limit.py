# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import prod,gcd
if not __debug__:raise RuntimeError
# Fix positive rational limit tau; force a rational product coefficient.
# Bracket t via monotonicity and test strict approximation direction algebraically.
count=0
for V in (1,2,7,16):
    for r in ([F(0),F(1,12),F(1,5),F(3,4)],[F(0),F(1,3),F(1,2),F(2,3)]):
        for tau in (F(1,5),F(2,3),F(1)):
            lim=prod(tau+2*V*x for x in r)/V**2
            for u in (10,300,10000):
                def f(t):
                    return prod(t+2*V*x+V*x*x/u for x in r)-lim*(V-t/u)**2
                assert f(F(0))<0<f(tau)
                lo,hi=F(0),tau
                for _ in range(28):
                    mid=(lo+hi)/2
                    if f(mid)<0:lo=mid
                    else:hi=mid
                assert 0<lo<hi<tau
                assert 1+(2*V*r[1]+V*r[1]**2/u)/hi>1+2*V*r[1]/tau
                count+=1
# Distinct terminal directions actually occur at small scale.
from collections import defaultdict
d=defaultdict(dict)
for n in range(2,25):
    for N in range(n+1,160):
        R=F(1,n*n)+F(1,N*N)
        if R*(n-1)**2>=1:continue
        for q in range(1,14):
            d[q*q*R][F(n,q)]=(n,N,q)
many=0
for omega,sol in d.items():
    if len(sol)<2:continue
    z=sorted(sol)
    u=z[0]
    for x in z[1:]:
        V=omega.numerator*omega.denominator;W=omega.denominator
        r=x-u
        assert 0<r<1
        assert (V*x*x-W*W-(V*u*u-W*W)-V*r*r)/(2*V*r)==u
        many+=1
assert many
print('exact brackets; distinct direction recoveries',count,many)
