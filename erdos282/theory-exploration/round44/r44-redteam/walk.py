# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite-state search for evasion with returns, using mod 3 but no other prime tests."""
from collections import Counter,deque
from math import isqrt
if not __debug__:raise RuntimeError()
C=Counter()
def change(u,v):
    return u*v<0 or isqrt(u*v)**2!=u*v
def search(d):
    # y=2 mod 3. Start after y-1 -> y+2; allow every denominator residue.
    Q=deque((2,3,r,()) for r in range(3))
    seen=set()
    while Q:
        state=Q.popleft()
        if state in seen: continue
        seen.add(state)
        h,u,b,changes=state
        a=(2+h)%3
        if not (a or b):continue
        if h>d:
            assert h==d+1 and u==3
            # Only an extra +3 could avoid introducing a third center here.
            assert len(changes)==2
            P,Z=changes
            assert P[0]%3==2 and Z[0]%3==0
            v=Z[1]
            A,B=45+12*v,-27-12*v
            assert v!=-3 and all(x<0 or isqrt(x)**2!=x for x in (A,B)),state
            assert Z[0]+3 not in (P[0],Z[0])
            C['negative' if v<0 else 'positive']+=1
            continue
        for v in range(3,-h,-2):
            if h+v==d:continue
            if (a+v)%3==0 and not a:continue
            new=changes
            if change(u,v):
                if all(z[0]!=h for z in changes) and len(changes)==2:
                    C['3 centers']+=1;continue
                # Last record at each of at most two centers; chronology retained.
                new=tuple(z for z in changes if z[0]!=h)+((h,u,v),)
            for n in range(3):
                if (a*n-b-a-v)%3==0:
                    Q.append((h+v,v,b*n%3,new))
    C['states']+=len(seen)
for d in range(8,34,3):search(d)
assert C['negative'] and C['positive'] and C['3 centers']
print(C)
