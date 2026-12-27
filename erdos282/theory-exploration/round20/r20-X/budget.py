# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Check the revised margins, run combinatorics and Lucas exponents."""
from fractions import Fraction as F
from math import gcd
from itertools import product
if not __debug__:raise RuntimeError("assertions required")
N=1024
d=(N+1)**2-1
eps=F(1,10**20)
e=18*N*eps+2*N*F(1,10**15)+F(1,10**12)
a=F(24*N,d)-F(1,40)+e
b=-(F(1,40)-12*N*eps)/d+e
assert a<-F(1,10**9) and b<-F(1,10**9)
assert F(1,2)-F(4,9)>F(2,40)
assert F(2005,1000)*F(100,149)**160<eps/8
assert F(50,98)>F(4,9)
print("PASS: adjusted budgets",a,b,"and 160-root concentration")
pairs=[]
for k in range(1,6):
    for l in range(1,8):
        e=gcd(2,l)
        if gcd(k,l)==1 and l-e<=k and 2*k-e<=l:pairs.append((k,l))
assert pairs==[(1,1),(1,2),(2,3),(3,4)]
for size in (7,8):
    words=[]
    for letters in product("DRST",repeat=size):
        s="".join(letters)
        if any(x in s for x in ("RR","SR","TR","RT","ST","TT","RS","SS","DS","DT")):continue
        if "DR" in s[:-1]:continue
        words.append(s)
    assert words and all("D"*(size-3) in s for s in words)
    assert any("D"*(size-2) not in s for s in words)
    print("interior length",size,"survivors",words)
print("PASS: exact ratio list and five consecutive D at interior length eight")
