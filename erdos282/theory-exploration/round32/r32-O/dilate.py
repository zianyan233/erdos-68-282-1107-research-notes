# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Necessary constraints at word 3: mixed angular comparison at lag t and 37t."""
from itertools import product
p=37
E={1:6,3:19,11:18,13:31,19:27,21:24,25:30,26:7,30:13,32:10}
def menu(a,b,x,y):
    v=(a+x+23)%p
    if v:return {v}
    if b==y:return set(range(1,p))
    return {(y-b)*pow(E[x],-1,p)%p}
def good(a,b,x,y,u,v):
    return bool(menu(a,b,x,y)&menu(a,b,u,v))
if not __debug__:raise RuntimeError()
for a in E:
    x=(-a-23)%p
    S=(a,x)
    if a>x:continue
    T=[z for z in product(S,repeat=6) if good(*z)]
    assert all(t[2]==t[4] or t[1]==(t[3] if t[2]!=t[0] else t[5]) for t in T)
    print(S,len(T),'admissible triples of pairs;',sum(t[2]!=t[4] for t in T),'distinct targets')
