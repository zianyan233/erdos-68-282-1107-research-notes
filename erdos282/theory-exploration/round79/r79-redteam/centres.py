# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd
from fractions import Fraction as F
if not __debug__:raise RuntimeError
def ord2(n):
    assert n
    return (n&-n).bit_length()-1
counts=[0]*3;odd=0;obs=0
# Directly synthesize solutions to the unshifted modular identity, not relying on greedy behavior.
for g in (1,3,9):
    for C in range(3,90):
        U=g*C
        for B in range(U//2+1,2*U):
            if gcd(B,U)>1:continue
            for d in (1,3,9):
                A=B+d
                for f in (-9,-3,1,2,3,5):
                    if U%2==0 and f%2==0:continue
                    den=g*f**4
                    rhs=-9*B**3*(3*A-f)**2
                    a=gcd(den,U)
                    if rhs%a:continue
                    M=U//a
                    r=rhs//a*pow(den//a,-1,M)%M
                    if r%2==0:r+=M
                    if r%2==0:continue
                    for n in (1,2,4,6,8,16,32):
                        m=n*B//U+1
                        if n>1 and not m%2:continue
                        j=m*U-n*B
                        E=n**5*g*r*f**4-9*j**3*(3*(n*d-j)-n*f)**2
                        assert E%(U*gcd(n,U)**4)==0
                        if n==1:odd+=1;continue
                        k=ord2(n);t=ord2(U)
                        assert E!=0
                        if t<k:assert ord2(E)==5*t;counts[0]+=1
                        elif t==k:assert ord2(E)==5*k;counts[1]+=1
                        else:assert ord2(E)==4*k+t;counts[2]+=1
                        obs+=1
print('even-centre valuations, total, odd controls',counts,obs,odd)
assert min(counts)>0
