# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from itertools import product
if not __debug__: raise RuntimeError("asserts required")
p=7
V={(x,y) for x,y in product(range(1,p),repeat=2) if (x*x-y*y)%p in (1,2,4)}
edges=[]
for x,y in V:
    for c,l in enumerate('DO'):
        u=(x*x*pow(y,-1,p)-(y-c)*pow(2,-1,p))%p
        for a,b in V:
            if a!=u:continue
            if ((4*b*b-4*u-y*y+1)%p==0 if c else (2*b-y)%p==0):
                edges.append(((x,y),l,(a,b)))
assert len(V)==12
assert {(a,b) for a,l,b in edges if l=='O'}==set(product([(3,1),(4,1)],[(2,3),(2,4)]))
paths=[(a,'') for a in V]
sizes=[]
for i in range(4):
    paths=[(b,w+l) for a,w in paths for z,l,b in edges if a==z and 'DD' not in w+l]
    sizes.append(len(paths))
assert sizes==[16,8,4,0]
assert (F(1,9)-7*F(1,91))*F(9,14)==F(2,91)
print('PASS mod 7 vertices/edges',len(V),len(edges),'no-DD paths',sizes,'exponent',F(2,91))
