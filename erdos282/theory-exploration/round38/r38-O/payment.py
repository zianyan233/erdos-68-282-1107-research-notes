# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check exponent payment even if a tracked prime takes several steps to leave."""
from fractions import Fraction as F
from math import gcd
from collections import Counter
if not __debug__:raise RuntimeError()
def ordq(n,p):
    v=0
    while n%p==0:n//=p;v+=1
    return v
C=Counter()
for a in range(2,180):
    for b in range(4*a+1,45*a,2):
        if gcd(a,b)>1:continue
        d=1+2*((a+b-1)//(2*a))
        h=a*d-b;g=gcd(h,b*d);y=b*d//g
        payment=1;partial=False;loss=False
        for p in (5,7,11,13,17,19):
            u,v=ordq(b,p),ordq(y,p)
            if u>v:
                assert ordq(g,p)==2*(u-v)+v
                payment*=p**(2*(u-v));partial|=v>0;loss=True
                C['full' if v==0 else 'partial']+=1
        if loss:
            assert g%payment==0
            assert (h//g)*payment<(1 if partial else 2)*a
            C['paying steps']+=1
print(C)
# Minimal log masses before the first u_l > P^(1/3) in the limit relaxation.
for n in (4,8,16,32):
    e=[F(1,3*2**i) for i in range(1,n+1)]
    print(n,'mass after worst deletion',sum(e[1:]),'final exponent',1-2*sum(e[1:]))
