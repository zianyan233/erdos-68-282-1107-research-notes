# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

import sys
from pathlib import Path
if not __debug__:raise RuntimeError
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round58/r58-O'))
from filter import passable
for d in (4,5,8,11):
    assert not any(passable(t,d) for t in range(d%3,120,3))
assert all(t%2==0 for t in range(2,120,3) if passable(t,14))
for sign,c in [(-1,4),(1,14)]:
    keep=[]
    for z in range(5,120):
        h=sign*z;s=h*h+h+1
        if c*9*z<3*s:keep.append((h,3*s))
    print(sign,'first three necessary rows',keep[:3])
