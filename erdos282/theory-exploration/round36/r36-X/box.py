# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""All defects: test both gcd arcs and the complementary large-denominator count."""
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for a in range(1,5):
    for n in range(5,251):
        for B in range(1,a*(2*n-1)):
            if gcd(a,B)>1:continue
            b=a*n*n-B
            m=isqrt((b*n*n-1)//B)+1
            u=gcd(n,m);v=gcd(b,m)
            L=(B*m*m-b*n*n)//gcd(B,n**4)
            w=L//gcd(L,m**4)
            assert L<=w*(u*v)**4
            C['heads']+=1;C['zero']+=int(not w)
            for d in (u,v):
                t=m//d
                assert (d*t-1)**2*B<b*n*n<=d*d*t*t*B
            if v**5>=n**4:
                j=b//v;t=m//v
                # j <= sqrt(a B) t <= j + (B + sqrt(a B))/v
                assert j*j<=a*B*t*t
                assert a*B*(t*v-1)**2<(b+B)**2
                assert (a*n*n-B)%j==0
                C['large v']+=1
                C['large v and j<n']+=int(j<n)
                C['large v and gcd(j,B)>1']+=int(gcd(j,B)>1)
print(C)
