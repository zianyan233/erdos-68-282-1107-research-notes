# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Stop a branch at its first nonsquare discriminant. Test simultaneous eliminability."""
from math import isqrt,prod
from fractions import Fraction as F
from pathlib import Path
import runpy
found=runpy.run_path(str(Path(__file__).resolve().parents[2]/'round26/r26-O/exit.py'))['proof']()
from collections import Counter
sizes=Counter()
for a,c in sorted(found):
    live={-F(c,a)**2};rejected=[]
    for j in range(1,11):
        new=set()
        for w in live:
            D=(j-1)**2-4*j*w
            b=D.denominator
            n=D.numerator*b
            if n<0 or isqrt(n)**2!=n:
                rejected.append(n);continue
            for e in (1,-1):new.add(((j-1)+F(e*isqrt(n),b))/2)
        live=new
        if not live:break
    assert not live
    q=found[a,c][0]
    impossible=any((v:=prod(n for i,n in enumerate(rejected) if mask>>i&1))>=0 and isqrt(v)**2==v
                   for mask in range(1,1<<len(rejected)) if mask.bit_count()%2)
    sizes[(j,len(rejected),impossible)]+=1
    if impossible:print('conflict',a,c,rejected)
print(sorted(sizes.items()))
