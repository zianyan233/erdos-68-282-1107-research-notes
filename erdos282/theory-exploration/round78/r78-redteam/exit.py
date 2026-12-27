# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import isqrt,gcd
if not __debug__:raise RuntimeError
stats=[0]*4
for a in (1,3):
    for d in range(1,90,2):
        for f in range(1-d,d):
            if f==0:continue
            M=9*a**3*(3*(d+a)-f)**2
            if M%f**4:continue
            y=M//f**4
            assert y==a*isqrt(y//a)**2
            t=isqrt(y//a)
            assert t*f*f==3*a*abs(3*(d+a)-f)
            stats[0]+=1
            if a!=1:continue
            for B in (0,2):
                C=B-1;D=C-y
                if not D%3:continue
                for P in (1,2):
                    A=B+d
                    if (A*P*P-B*P+C)%3 or not (A*P-B)%3:continue
                    if B==2:
                        assert t%3==0 and (P+d)%3==0
                        stats[P]+=1
                    else:
                        assert d%3==1
                        stats[3]+=1
print('negative raw rows; B=2 cases by P; B=0 cases',stats)
