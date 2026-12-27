# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Check both sides of the last passage in a bounded padded corridor."""
from verify import forward,turn,series,gcd,lru_cache
@lru_cache(None)
def padded(T,d,m,L,R):
    assert T%3==d%3!=0
    T+=24*m
    lo=-L; hi=d+R
    def ok(i):
        return i not in (0,d) and (T+i)%3
    states={(i,i-j,b2)
            for i in range(lo,lo+3) if ok(i)
            for j in range(i-3,lo,2) if ok(j)
            for b in range(1,m) if gcd(m,b)==1
            for b2 in forward((T+j)%m,i-j,b,m)}
    todo=list(states)
    while todo:
        i,u,b=todo.pop();y=T+i
        for j in range(i+3,lo-1,-2):
            if not ok(j):continue
            v=j-i
            if not turn(y,u,v,m):continue
            for b2 in forward(y%m,v,b,m):
                if j>hi:return True
                w=(j,v,b2)
                if w not in states:
                    states.add(w)
                    todo.append(w)
    return False

if __name__=='__main__':
    for sign,ds in [(-1,(7,10,13,16,19)),(1,(17,20,23,26))]:
        pairs=series(sign,ds,False)
        count=len(pairs)
        for L in [2,4,6,8,10,15,20]:
            for d in ds:
                pairs={(M,z) for M,z in pairs if padded((M+d*z if sign<0 else M-d*(z+1))%840,d,35,L,L)}
                assert len(pairs)==count
        print(sign,count,"joint classes unchanged for margins 2,4,6,8,10,15,20")
