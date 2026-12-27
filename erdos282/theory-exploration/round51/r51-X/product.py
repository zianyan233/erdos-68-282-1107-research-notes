# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Terminal product triples, with optimal cancellation rebound by a common scale."""
from math import gcd,isqrt
if not __debug__:raise RuntimeError()
best=(0,1);hits=0
for b in range(2,301):
    for a in range(max(b+1,isqrt(b**3//2)),min(10001,2*b*b+10)):
        if gcd(a,b)!=1:continue
        D=a*a+b*b+1
        # can take a common scale s containing the remaining square part
        # only if the first strict gap survives. Try exact small scales.
        L=a*b
        t=gcd(L*L,D)
        assert t==gcd(b*b,a*a+1)*gcd(a*a,b*b+1)
        if t*D<=L*L:continue
        for s in range(1,9):
            if (s*b-1)**2*D >= (L*s)**2 or (s*a-1)**2*(b*b+1)>=(L*s)**2:break
            T=gcd((s*L)**2,D)
            if T*best[1]>best[0]*s*L:
                best=(T,s*L);w=(s,b,a,D,T)
            if T>s*L:
                hits+=1
                if hits<5:print('N>q',s,b,a,D,T,s*L)
print('hits',hits,'best ratio',best,'scale b a sum gcd',w)
