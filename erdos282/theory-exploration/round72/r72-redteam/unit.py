# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Necessary local odd tests on relaxed residues; these are not survivor examples."""
from math import gcd
if not __debug__:raise RuntimeError
rows=[0,0];even=0
for A in range(3,801):
    B=A-1
    for C in (A,A+2):
        if C%3!=2 or gcd(C,B)>1 or C>=2*B:continue
        if not any((j*j+C-B)%B==0 for j in range(B)):continue
        if C==A+2:
            assert B%4==2 and B%3==2
            for p in range(3,B+1,2):
                if B%p==0 and all(p%j for j in range(2,1+int(p**.5))):assert p%3==1
            even+=1
        else:assert A>=11
        for f in (-1,1):
            P=(3*f*B)%C
            b=(A*P-B)%C
            q=(b*P*pow(B,-1,C))%C
            out=(-b*P*q)%C
            assert out==(9 if C==A else 243*(6*f+1)**2)%C
            rows[C!=A]+=1
for C in (1,2):
    for f,d in ((1,2),(-1,1)):
        if (d+f*C)%3:assert C==2 and (d+f*C)%3==f%3
primes=[7,11,13,17,19,23]
for u in range(1,27,2):
    if u%3 and any(u%p==0 for p in primes):assert u in primes
print('head congruences per branch, even-B controls',rows,even)
assert all(rows) and even
