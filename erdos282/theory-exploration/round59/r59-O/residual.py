# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exploratory local filters, not simultaneous realizability."""
from pathlib import Path
from math import gcd
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round58/r58-O'))
from filter import passable
if not __debug__:raise RuntimeError()
ds=tuple(range(7,32,3))
base=set()
for k in range(0,120,20):
    for d in range(19,120,20):
        P=d*k+1;Q=2*P+d
        if gcd(P*Q,30)>1 or (P*Q-Q*k-1)%3!=1:continue
        base.add((P*Q%120,(-Q*k-1)%120))
print('base',sorted(base))
for p in [7,11,13,17,19]:
    ok=set()
    for k in range(p):
        for d in range(p):
            P=d*k+1;Q=2*P+d
            if P*Q%p==0:continue
            for M,y in base:
                def test(g):
                    a=(M+g*y)%120
                    b=P*Q-g*(Q*k+1)
                    return passable(a+120*((b-a)*pow(120,-1,p)%p),g,p)
                if all(test(g) for g in ds):
                    ok.add((k,d));break
    print(p,len(ok),sorted(ok)[:15])
