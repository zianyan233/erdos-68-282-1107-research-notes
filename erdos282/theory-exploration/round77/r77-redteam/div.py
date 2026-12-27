# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd,isqrt
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError
seen=Counter();tested=0;nonzero=0
# Exhaust all signed equalities for short d without choosing signs of h in advance.
for j,r in product((-3,-1,1,3),repeat=2):
    for d in range(1,501,2):
        for f in range(-d,d+1):
            if not f or f**4*r!=9*j**3*(3*(d-j)-f)**2 or (d>j and abs(f)==d):continue
            assert j==r and f%(3*abs(j))==0
            h=f//(3*abs(j))
            assert d==j+abs(j)*(h*h+h)
            if abs(j)==1:
                # B divisible by 3: both following heights must be units.
                if (d+j)%3:continue
                assert j==-1 and h%3==1
            seen.setdefault(j,d)
            seen[j]=min(d,seen[j])
assert seen[-3]==33 and seen[-1]==19 and 1 not in seen
# Check eliminant from raw transitions modulo C, including nonzero multiples of C.
for C in range(11,86):
    if C%3==0:continue
    for j in range(-7,8,2):
        B=C-j
        if gcd(B,C)>1:continue
        for d in range(1,26,2):
            A=B+d
            for P in range(1,C):
                if gcd(P,C)>1:continue
                f=3*B*pow(P,-1,C)%C
                if f>C//2:f-=C
                if not 0<abs(f)<=2*d:continue
                b=A*P-B;x=b*P*pow(B,-1,C)%C
                r=(-b*P*x)%C
                if r>C//2:r-=C
                if not r:continue
                E=r*f**4-9*j**3*(3*(d-j)-f)**2
                assert E%C==0
                nonzero+=E!=0;tested+=1
print('minimum before positive refinements',sorted(seen.items()),'signed modular tests, nonzero',tested,nonzero)
