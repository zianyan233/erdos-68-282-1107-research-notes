# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact scaled determinant-line counts including parallel vectors, before the sieve."""
from math import gcd
from collections import Counter
from random import Random
if not __debug__:raise RuntimeError()
rng=Random(57)
C=Counter()
P=10007
for D in (18,55,120,240):
    for v in [0,P,2*P,1,3*P-1]+[rng.randrange(1,3*P) for _ in range(20)]:
        # shortest by enumeration in the scaled disk of radius 3
        vec=[]
        for d in range(-3*D,3*D+1):
            y=d*v//(3*P)
            for j in range(y-1,y+2):
                u=d*d*P*P+(3*P*j-d*v)**2*D*D
                if 0<u<=9*P*P*D*D:vec.append((u,d,j))
        ll,a,b=min(vec)
        assert gcd(a,b)==1
        par=sum(d*b==j*a for _,d,j in vec)
        assert par*par*ll<=36*P*P*D*D
        for h in range(1,3*D+1):
            num=sum(d*b!=j*a and u*h*h<=9*P*P*D*D for u,d,j in vec)
            assert num*h*h<=18*D
            C['disk tests']+=1
            C['nonempty off line']+=int(num>0)
            if ll*h*h>9*P*P*D*D:break
        C['lattices']+=1
        C['parallel']+=par
print(C)
