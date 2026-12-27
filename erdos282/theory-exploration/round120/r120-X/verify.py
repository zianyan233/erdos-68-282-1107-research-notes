# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from itertools import product
from math import prod, sqrt

def capacities(a):
    totals, e = [0]*4, [0]
    for k in range(len(a)+4):
        if k<len(a): totals[k%4]+=a[k]
        e.append(max(totals))
    m=[0]+[e[k]-e[max(0,k-4)] for k in range(1,len(e))]
    return max(totals), m

def test(a):
    E,m=capacities(a)
    assert all(sum(m[r::4])==E for r in range(4))
    for t in range(1,13):
        free=m.copy()
        for j,mult in enumerate(a):
            for _ in range(mult):
                place=next(d for d in range(1,len(m)) if d<=t+j and (d-t-j)%4==0 and free[d])
                free[place]-=1
        if t<=4:
            # With this shift, the quotient at each cycle residue
            # vanishes precisely when a zero factor remains unused.
            if t==1: signs=[False]*4
            signs=[b or not sum(free[r::4]) for r,b in enumerate(signs)]
        if t==4: assert all(signs)

cases=0
for aa in product(range(3),repeat=7):
    if not aa[0]:continue
    test(aa);cases+=1
print('matched products:',cases)
for v in [[-1,0],[-2,-1],[0,-1],[-1,-2],[3,4],[5,7]]:
    for _ in range(9): v.append((v[-2]+1)*v[-1]-1)
    for j in range(1,len(v)-4):
        a,u,z=v[j-1]+1,v[j],v[j+2]
        quotient=a*z*(z+1)-a*u-a+1
        assert v[j+4]==u*quotient
        if v[0]<2:assert quotient==1
print('ratio and zero-cycle specializations: OK')

