# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite overgraph: no multiples of 3; heights measured from T, entry/exit forced."""
from math import gcd
from functools import lru_cache
from collections import deque
if not __debug__:raise RuntimeError()
@lru_cache(None)
def ok(y,u,v):
    k=gcd(2*y,8)
    return (u-v)%k==0
def path(d,T,ok=ok):
    start=d%3; end=d-start
    if end<start:return
    q=deque([(start,3,[start])]);seen=set()
    while q:
        h,u,p=q.popleft()
        if (h,u) in seen: continue
        seen.add((h,u))
        if h==end and ok(T+h,u,3):return p
        for v in range(3,-h,-2):
            if h+v>=d or (T+h+v)%3==0:continue
            if ok(T+h,u,v):q.append((h+v,v,p+[h+v]))
if __name__=='__main__':
    for d in range(4,15):
        if d%3==0:continue
        print(d,[(T%8,path(d,T)) for T in range(d%3,24,3) if path(d,T)])
