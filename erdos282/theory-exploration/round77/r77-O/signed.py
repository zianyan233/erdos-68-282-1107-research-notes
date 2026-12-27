# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from collections import defaultdict
from itertools import product
if not __debug__:raise RuntimeError
rows=defaultdict(list)
for j,r in product((-3,-1,1,3),repeat=2):
    for d in range(1,650,2):
        for f in range(-d,d+1):
            if not f or r*f**4!=9*j**3*(3*(d-j)-f)**2:continue
            for B in (0,1,2):
                if (B+j)%3==0 or (B+j+r)%3==0:continue
                if not any(((B+d)*p*p-B*p+B+j)%3==0 and ((B+d)*p-B)%3 for p in (1,2)):continue
                rows[j,r].append((d,f,B))
for key,v in sorted(rows.items()):print(key,len(v),v[:6])
