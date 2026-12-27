# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Reject every departure from the unit +3 branch at 4,7,...,64.
No assumption on 3 after the initial denominator. All cancellations are tried."""
from local import *
@lru_cache(None)
def possible(x,a,h,y,g):
    if x==0:return True
    return any(((h*a-x)*r*r-h*(g*y-a))%(2*a)==0 for r in range(1,2*a,2))
def verify():
    S=start()
    counts=[]
    for a in range(4,67,3):
        x=0 if a==4 else a-3
        nxt=[(y,g,t) for y,g,t in branch(a,S) if possible(x,a,1,y,g)]
        S,=[t for y,g,t in nxt if y==a+3 and g==1]
        bad={(a,y,g,t) for y,g,t in nxt if y!=a+3}
        row=[]
        while bad:
            row.append(len(bad))
            assert len(row)<64 and len(bad)<5000,(a,row)
            bad={(z,y,g,T) for x,z,h,s in bad for y,g,T in branch(z,s) if possible(x,z,h,y,g)}
        counts.append((a,len(row),sum(row)))
    print('height, max extra steps incl departure, states',counts)
    print('reached',a+3)
if __name__=='__main__':verify()
