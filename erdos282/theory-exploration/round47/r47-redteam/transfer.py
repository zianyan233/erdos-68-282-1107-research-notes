# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Verify the bounded-event polynomial majorant against all configurations, not a stochastic sample."""
from math import comb
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
n=11
def subs(w):
    i=w
    while i:
        yield i
        i=(i-1)&w
    yield 0
for mask in (11,341,631):
    f=[int(i.bit_count()>=4 and (i&mask).bit_count()<=1) for i in range(2**n)]
    c=f.copy()
    for j in range(n):
        for i in range(2**n):
            if i>>j&1:c[i]-=c[i^(1<<j)]
    for i in range(2**n):
        D=[0]*(n+1)
        for a in subs(i):
            assert abs(c[a])<=1<<a.bit_count()
            D[a.bit_count()]+=c[a]
        assert sum(D)==f[i]
        for h in range(1,n+2):
            assert abs(f[i]-sum(D[:h]))<=(1+3**h)*comb(i.bit_count(),h)
            C['truncations']+=1
# Single-step upper Bonferroni test with keep probability 5/8 instead of 1-1/e.
for j in range(36):
    for k in range(0,36,2):
        upper=sum((-5)**i*8**(j-i)*comb(j,i) for i in range(min(k,j)+1))
        assert upper>=3**j
        C['upper bounds']+=1
print(C)
