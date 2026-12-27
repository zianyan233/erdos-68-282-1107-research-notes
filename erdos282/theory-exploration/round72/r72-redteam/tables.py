# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test exact power rows and denominator margins, no approximate roots."""
from fractions import Fraction as F
from math import gcd
if not __debug__:raise RuntimeError
rows=set()
for k in range(1,101):
    for l in range(1,1003):
        if gcd(k,l)==1 and l-gcd(l,2*k)<=min(k,2*l-2*k):rows.add((k,l))
assert rows=={(1,1),(1,2),(2,3),(3,4)}
assert 200*(6002*F(1,10**14)+4*F(1,10**16))<1
assert F(25,1000)+1102*F(1,10**14)<F(24,100)
print('rows',sorted(rows))
cases=0
for k,l in rows:
    for a in range(3,50):
        b=F(a,a-1);w=b**k;W=b**l
        z=w+1/w;j=b+1/b;y=b**2+b**-2
        H=F(a+1,a);n=H*z/2;x=H*(w-1/w)/2
        X=x*n/H;m=X*(W*W+1)/(W*W-1)
        C=2*m-2*n*n/H+H;K=2*X/(W-1/W);r=W+1/W
        if (k,l)==(1,1):assert (C,K,r)==(H,n,z)
        if (k,l)==(1,2):assert (C,K,r)==(0,H/2,z*z-2)
        if (k,l)==(2,3):
            assert (C,K,r)==(H/(z+1),C*j*z/2,j*(z-1))
            assert 0<K/(r+1)-C/2<2/j**2
        if (k,l)==(3,4):assert (C,K,r)==(H/y,C*(y*y-1)/2,y*y-2)
        cases+=1
print('exact symbolic substitutions',cases)
