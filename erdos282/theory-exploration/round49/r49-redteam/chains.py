# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact finite slice counts with a zero at i; enumerate all inverse-square branches, without sampling."""
from collections import Counter
from itertools import product
if not __debug__:raise RuntimeError()
C=Counter()
for p in [7,11,19]:
    Q={t*t%p for t in range(1,p)}
    for k in (1,2,3,4):
        for i in range(k+1):
            starts=[0] if i>0 else list(range(p))
            for seed in starts:
                count=0
                for digs in product(Q,repeat=k):
                    a=[seed]*(k+1)
                    for j in range(i,0,-1):a[j-1]=(a[j]+digs[j-1])%p
                    for j in range(i,k):a[j+1]=(a[j]-digs[j])%p
                    if i:assert a[i-1] in Q
                    if i<k and seed==0:assert a[i+1]!=0 and a[i+1] not in Q
                    count+=all(a[j] and a[j] not in Q for j in range(1,k+1) if j!=i and j!=i-1)
                    C['chains']+=1
                # Only checks the one-step random choices; privacy is a separate condition.
                assert count*4**k>=len(Q)**k
                C['slices']+=1
print(C)
