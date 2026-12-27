# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Use the numerator/denominator recurrence directly, no two-step formula.
Retain the supplied denominator residue across the entire common word."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round63/r63-O'))
import local
if not __debug__:raise RuntimeError
local.primes+=tuple(p for p in range(48,252) if all(p%i for i in range(2,int(p**0.5)+1)))
S=tuple(frozenset(range(1,local.mod(p),2)) if p==2 else frozenset(range(local.mod(p))) for p in local.primes)
rows=[]
for a in range(2,72):
    opts=list(local.branch(a,S))
    S,=[t for y,g,t in opts if y==a+1]
    bad={(y,t) for y,g,t in opts if y!=a+1}
    row=[]
    while bad:
        row.append(len(bad))
        assert len(row)<65 and len(bad)<5000,(a,row)
        bad={(z,t) for x,u in bad for z,g,t in local.branch(x,u)}
    rows.append((a,len(row),sum(row)))
print('through',a,'deepest',max(rows,key=lambda k:k[1]),'states',sum(r[2] for r in rows))
