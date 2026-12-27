# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test the inverse discrimination using only forward denominator transitions."""
from math import isqrt
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
if not __debug__:raise RuntimeError()
with redirect_stdout(StringIO()):
    ok=run_path(str(Path(__file__).resolve().parents[1]/'r50-O/bridge.py'))['ok']
def feasible(p,heights):
    B=set(range(1,p))
    for a,t in zip(heights,heights[1:]):
        if a%p==0:
            if not t%p or -t%p not in B:return False
            B=set(range(1,p))
        else:
            B={b*(b+t)*pow(a,-1,p)%p for b in B if (b+t)%p}
        if not B:return False
    return bool(B)
profiles=forbidden=bridges=loose=0
for p in range(5,180):
    if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
    Q={i*i%p for i in range(p)}
    if p<80:
        for w in [1,-1,-5,-7]:
            for h in range(p):
                A=[h+3*i for i in range(-p,1)]+[h+w+3*i for i in range(p+1)]
                j=max(i for i,a in enumerate(A) if a%p==0)
                loose+=int(ok(p,w,h)!=feasible(p,A[:j+1]))
                assert ok(p,w,h)==feasible(p,A[:j+2]);bridges+=1
    if p<=11:continue
    for v in [1,3]:
        for d in range(p):
            for r in range(1,10):
                if (d-r*v)%p==0:continue
                heights=[d-r*v]+[i*v for i in range(-r,2)]
                profiles+=1
                signs=[-i*(3*i+4) for i in range(1,r)]+[v*(r*(r+4)*v-4*d),r*v*(4*d-3*r*v)]
                if all(s%p not in Q for s in signs):
                    assert not feasible(p,heights);forbidden+=1
print("omitting final outgoing",loose,"switch endpoint comparisons",bridges,'profiles',profiles,'forbidden confirmed',forbidden)
