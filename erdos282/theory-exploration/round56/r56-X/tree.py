# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Reverse every possible prefix by the skip/take test, not just the ordinary ones."""
from fractions import Fraction as F
from collections import Counter
from math import gcd
if not __debug__: raise RuntimeError()
def dfs(k,t,word):
    if k<2:
        yield t,word
        return
    y=F(1,k*k)
    if t<y:yield from dfs(k-1,t,word)
    yield from dfs(k-1,t+y,(k,)+word)
def sf(q):
    d=2
    while d*d<=q:
        if q%d==0:
            q//=d
            if q%d==0:return False
        d+=1
    return True
for tail in [(5,13,65),(10,26,130),(13,34,442),(58,338,4901)]:
    c=Counter();winners=[]
    t=sum(F(1,i*i) for i in tail)
    for x,v in dfs(tail[0]-1,t,tail):
        c[len(v)]+=1
        # product of primes through 58 and those of the tail covers the support
        q=x.denominator
        if any(q%(i*i)==0 for i in range(2,59)):continue
        if sf(q):winners.append((str(x),v))
    print(tail,sum(c.values()),max(c),winners)
