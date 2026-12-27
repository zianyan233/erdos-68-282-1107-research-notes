# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Replay the searches; independently inspect each surviving Chebyshev edge."""
import sweep
import maps
from search import *


def values(poly, n):
    y=0
    for c in poly:y=y*n+c
    return y


def dickson(j,n):
    x,y=2,n
    for _ in range(j):x,y=y,n*y-x
    return x


a,s=sweep.searchgraph(10,24,6)
assert not s and a
for (b,A),paths in a.items():
    j=weight(b)
    assert A==(1,)
    for (e,G),q,d,lam in paths:
        assert G==(1,) and d*weight(e)==2*j and lam==4
        for t in range(3,3+2*j+3):
            X=dickson(j,t)
            assert values(poly(b),t)==X-2
            assert values(poly(q),t)==X+2
            assert values(poly(e),dickson(d,t))==X*X-4
            assert sweep.F(1,X-2)-sweep.F(1,X+2)==sweep.F(4,X*X-4)
print("All recovered cycling traces collapse to ordinary gap halving.",flush=True)

a,s=maps.explore(6,2,6,24)
assert not s and not a
print("No further cycle found in this dictionary.",flush=True)

