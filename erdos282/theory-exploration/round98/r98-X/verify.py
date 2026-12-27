# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite checks for R98-X; no external packages."""
from fractions import Fraction as F
from math import gcd,isqrt
from itertools import product


def same(a,b):
    return isqrt(a*b)**2 == a*b


def edges():
    total = equal = false_match = 0
    for B in range(30,2401):
        for A in range(1,min(44,(B-1)//16)+1):
            if gcd(A,B) != 1: continue
            n = isqrt((B-1)//A)+1
            if A*n*n == B: continue
            S = F(A,B)-F(1,n*n)
            C = S.denominator
            D = A*C-B*S.numerator
            G = gcd(B,C)
            assert n*n*D == B*C
            assert gcd(D,B)==gcd(D,C)==G
            assert G*G % D == 0
            assert D*(n*n) > A*C*(n-1)**2
            total += 1
            if B==C:
                assert B%(n*n)==0 and A-S.numerator==B//(n*n)
                equal += 1
            elif same(B*B-4,C*C-4):
                false_match += 1
    print("ordinary edges:",total,"equal denominators:",equal,
          "unequal denominators with same unshifted label:",false_match)
    assert total and equal


def grid():
    for num in range(490,1381):
        q=F(num,1000)
        assert min(abs(q-1),abs(2*q-1)) <= F(38,100)
        upper=0
        for e,f in product([-1,1],repeat=2):
            values=[2*e*q*a+2*f*b for a,b in product(range(11),repeat=2)]
            upper+=F(sum(values)-min(values),4)
        assert upper==10*(q+1)
        assert upper-120*F(1,2) < -30
    print("slope and flip-grid margins: OK")


def traces():
    # Pell trace recurrence B_k=U^k+U^-k with integral initial trace b.
    for b in range(3,24):
        B=[2,b]
        for _ in range(98):
            B.append(b*B[-1]-B[-2])
        for i,j in product(range(1,25),repeat=2):
            assert same(B[i]**2-4,B[j]**2-4)
            G=gcd(B[i],B[j])
            if (i//gcd(i,j))%2 != (j//gcd(i,j))%2:
                assert G<=2
            for r in (1,2):
                # Norm divisibility in the same quadratic field, integral labels.
                m=2*abs(r*i-j)
                if m:
                    val=abs(2-((-1)**(r+1))*B[m])
                    assert val%(G*G)==0
    print("Pell trace norm divisibility: OK")


if __name__ == "__main__":
    edges()
    grid()
    traces()

