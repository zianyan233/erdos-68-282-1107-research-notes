# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Look for algebraically sustainable upper-cell identities, not long ordinary runs."""
from math import isqrt,gcd


def step(a,k,c):
    # R=1/a^2-c/(ak)^2; n=a+1.
    V=(2*a+1)*k*k-c*a*(a+2)
    if V<=c or k*k<=c:return
    v=isqrt(V)
    if v*v!=V:return
    y=a*k*(a+1)
    if y%v:return
    return y//v,v


if __name__=='__main__':
    groups={}
    for a in range(4,160):
        for k in range(2,500):
            # c < 2k^2/a ; choose small gaps from above.
            for c in range(1,min(40,2*k*k//a)+1):
                t=step(a,k,c)
                if t is None:continue
                u=step(*t,c)
                if not u:continue
                assert c!=1
                groups.setdefault(c,[]).append(((a,k),t,u))
    for c,L in groups.items():
        print(c,len(L),L[:3])
    print('two-step matches',sum(map(len,groups.values())))

