# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import prod,log10
def calc(a,b,r,m=1,beg=(6,13),i=14):
    v=[F(x) for x in beg]
    for j in range(i+r+2): v.append((v[-2]+a)*v[-1]+b)
    X=prod(v[i:i+r])**m
    Z=[(X*(v[i+k]/v[i+k+r])**m)**2 for k in range(3)]
    D=Z[0]-round(Z[0])
    return [D,Z[1]-1,Z[2]]
def size(x):
    if x==0:return 'zero'
    return ('+' if x>0 else '-')+'1e%.2f'%(log10(abs(x.numerator))-log10(x.denominator))
if __name__=='__main__':
    for params in [(-1,1,2),(-1,-1,2),(-1,2,2),(0,-1,3),(-2,3,3),(1,-1,4)]:
        for m in range(1,4):
            q=calc(*params,m)
            print(params,m,list(map(size,q)),size(q[0]/q[1]) if q[1] else '?')

