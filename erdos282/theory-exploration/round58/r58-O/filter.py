# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Certified overgraph for the last crossing, allowing every return."""
from math import gcd
from functools import lru_cache
from collections import deque
from wheel import center
if not __debug__:raise RuntimeError()
@lru_cache(None)
def basic(y,u,v):
    if (u-v)%gcd(2*y,8):return False
    if 15**8%abs(u*v)==0:return center(y,u,v)
    return True
@lru_cache(None)
def passable(T,d,p=5):
    assert T%3==d%3!=0
    lo=d%3;hi=d-lo
    if hi<lo:return False
    def step(i,j,b):
        return {b*r%p for r in range(1,p) if ((T+i)*r-b-T-j)%p==0}
    states={(lo,3,z) for b in range(1,p) for z in step(lo-3,lo,b)}
    q=deque(states)
    while q:
        i,u,b=q.popleft()
        if i==hi and basic(T+i,u,3) and step(i,i+3,b):return True
        for v in range(3,-i,-2):
            if i+v>=d or (T+i+v)%3==0 or not basic(T+i,u,v):continue
            for z in step(i,i+v,b):
                st=(i+v,v,z)
                if st not in states:
                    q.append(st);states.add(st)
    return False
if __name__=='__main__':
    for d in (4,5,7,8,10,11,13,14,16,17,19,20):
        print(d,[i for i in range(d%3,120,3) if passable(i,d)])
    for d in (7,10,13,16,19,22,25,28,31):
        cases=set()
        for h in range(0,120,2):
            for a in range(1,120,2):
                P=a*h+1;Q=2*P+a
                M=P*Q;y=-Q*h-1
                if gcd(M,30)>1 or (M+y)%3!=1:continue
                if all(passable((M+j*y)%120,j) for j in range(7,d+1,3)):
                    cases.add((h,a))
        print('through',d,len(cases),sorted({x for x,y in cases}),sorted({y for x,y in cases}))
