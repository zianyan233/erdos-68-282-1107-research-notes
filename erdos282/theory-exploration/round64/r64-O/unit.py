# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Is the restart forced by 2 itself, without importing any landing information?"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round63/r63-redteam'))
from escape import options,primes,M
if not __debug__:raise RuntimeError()
def free():
    return (0,2,1,tuple(frozenset(range(1,M[p],2)) if p==2 else frozenset(range(M[p])) for p in primes))
def certify(bound,steps):
    head=free();rows=[]
    for x in range(2,bound+1):
        nxt=list(options(head))
        head,=[s for s in nxt if s[1]==x+1]
        alts={s for s in nxt if s[1]!=x+1}
        sizes=[]
        while alts:
            sizes.append(len(alts))
            if len(sizes)>steps or len(alts)>2000:
                print('not proved',x,sizes[:12]);return False
            alts={v for u in alts for v in options(u)}
        rows.append((x,len(sizes),sum(sizes)))
    print('unit forced through input',bound,'states',sum(r[2] for r in rows),'deepest',max(rows,key=lambda x:x[1]))
    return True
if __name__=='__main__':assert certify(71,40)
