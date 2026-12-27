# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Full residue transition checks for initial weighted graph (necessary conditions only)."""
from math import gcd
if not __debug__:raise RuntimeError('assertions required')
def check(p,bound):
    M=24*p
    V=[(a,b) for a in range(M) if gcd(a,3*p)==1 for b in (1,3,5,7)]
    E=[]
    for x in V:
        a,b=x
        for y in V:
            c,d=y
            n=b*d%8
            if (a*n-b-c)%8==0:E.append((x,y,3-(a+3-c)%M))
    f=dict.fromkeys(V,0)
    for _ in range(len(V)):
        for x,y,delta in E:f[y]=max(f[y],f[x]+delta)
        if bound is None and max(f.values())>3*(len(V)-1):
            print('positive cycle forced',p);return
        if all(f[y]>=f[x]+delta for x,y,delta in E):
            assert max(f.values())==bound
            print('PASS potential',p,bound);return
    raise AssertionError
for p,b in [(5,16),(7,64),(11,None)]:check(p,b)
