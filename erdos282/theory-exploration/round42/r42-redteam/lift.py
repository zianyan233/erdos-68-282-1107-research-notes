# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Re-center exact ceiling polynomials and verify divided Taylor marking, including composite moduli."""
from fractions import Fraction as F
from math import comb
from collections import Counter
if not __debug__: raise RuntimeError()
C=Counter()
R=256;eta=F(1,4);ell=int(R*eta**2);T=2**220
def ceil(x):return -(-x//1)
def nearD(x,D):return D*((x/D+F(1,2))//1)
for D in (2,3,4,9,15,49,143,385):
    for d in range(1,6):
        B=D*T**d*2**30
        for h in (1,2,7,13):
            # X(a)=BT/(T-a)+offset+3a/(2Rh) has one small nonzero marked error.
            for residue in {0,1,D-1}:
                def coef(a,i):
                    c=F(B*T*h**i,(T-a)**(i+1))
                    if i==0:c+=residue-F(1,2)+F(3*a,2*R*h)
                    if i==1:c+=F(3,2*R)
                    return c
                def poly(a):
                    L=[ceil(coef(a,0))]
                    for i in range(1,d+1):
                        v=coef(a,i);j=nearD(v,D);c=v-j
                        if i==1:assert 1-eta<=c*R<=2+eta
                        else:assert abs(c)*R**(2*i)<=1+eta
                        L.append(j)
                    return L
                v=poly(0)
                assert v[0]%D==residue
                for s in (-ell,-3,1,ell):
                    w=s*h;A=poly(w)
                    assert A==[sum(comb(j,i)*v[j]*s**(j-i) for j in range(i,d+1)) for i in range(d+1)]
                    for t in (-ell,0,ell):
                        n=ceil(coef(w+h*t,0))
                        assert sum(x*t**i for i,x in enumerate(A))==n and n%D==residue
                        C['values']+=1
                    C['translated']+=1
# Ordinary marks can freeze the rounding rule without freezing residues.
for j in range(11):
    assert ceil(13+j-F(1,3)+F(j,64))==13+j
assert len({(13+j)%3 for j in range(11)})==3
print(C)
