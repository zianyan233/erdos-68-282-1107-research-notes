# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact power ledger and polynomial family for collisions before halving runs."""
from fractions import Fraction as F
from math import gcd, isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
# Coefficients after pulling out eta from exponents.
eta=F(1,20);rate=2+eta/4
reg=1+(2+eta/2)*rate+eta/4
one=F(5,2)*rate
two=F(9,2)*rate
coll=2+(9+4*eta)*F(3,2)+eta/2
assert 7*rate*eta<1 and max(reg,one)<=two
assert coll*eta< F(1,2)+two*eta < 1
assert 1-F(8,17)-7*eta/2>(F(3,2)+eta/4)*eta
print('eta,initial,D,DD,C,total exponent',eta,reg,one,two,coll,F(1,2)+two*eta)
C=Counter()
def step(n,h):
    z=n*n/h
    num=z*z-n*n
    y=isqrt(int(num))+1
    assert (y-1)**2<num<y*y
    return y,2*y-2*z+h
for V in range(1,10):
    for U in range(1,2*V):
        if gcd(U,V)!=1:continue
        h=F(U,V)
        for N in range(13,224):
            if N*N%U:continue
            z,c=step(N,h)
            assert c==h
            g=F(N)
            for s in range(3):
                assert g.denominator==1
                ratio=F(2**s*g,h)
                for _ in range(s):ratio=2*ratio**2-1
                assert z==g*ratio
                q=(z*z/g).denominator
                assert U**(2**(s+1))%q==0 and q<=U**2
                y,c=step(z,g)
                K=c*g*ratio**2+(g-c)**2/4
                assert K==y*y-(z*z/g)**2+z*z
                if c:
                    B=q*q*(g*g-c*c)
                    L=q*q*K
                    assert B.denominator==L.denominator==1
                    L=int(L)
                    R=1/((F(y**4)/K)-y*y)
                    assert R.numerator==L//gcd(L,y**4)
                    assert R.numerator*B**4%L==0
                    C['exit '+str(s)]+=1
                    break
                z,g=y,g/2
            else:C['long']+=1
print('PASS',C)
