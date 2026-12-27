# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Residue menus on first cycle. Keep actual necessary conditions only."""
from itertools import product
A=[8,11,16,13,16,11,8,13]
def edges(p,i):
    a=A[i];c=A[(i+1)%8]
    return [(b,b*(b+c)*pow(a,-1,p)%p) for b in range(1,p) if (b+c)%p] if a%p else [(p-c%p,v) for v in range(1,p)]
def menus(p):
    W=[set(range(1,p)) for _ in A]
    for _ in range(50):
        V=[]
        for j in range(8):
            f={v for b,v in edges(p,(j-1)%8) if b in W[j-1]}
            b={b for b,v in edges(p,j) if v in W[(j+1)%8]}
            V.append(W[j]&f&b)
        if W==V:break
        W=V
    assert all(W)
    return W
for p in (11,13):
    for j,W in enumerate(menus(p)):
        D={(x+y+A[(j+1)%8])%p for x,y in product(W,repeat=2)}
        print(p,j,sorted(W),'D zero',0 in D,'characters',sorted({pow(t,(p-1)//2,p) for t in D}))
