# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Enumerate the surviving progression ratios below 256."""
from itertools import combinations_with_replacement,product
from math import isqrt
from profiles import profiles


def patterns():
    pairs=set()
    for S in combinations_with_replacement((1,3,5,7),3):
        for A in profiles(S):
            slots=[(r,1 if w=='01' else 2,w) for r,w in zip(S,A) if w]
            assert 1<=len(slots)<=2
            assert all(r==7 for r,e,w in slots if e==1)
            if len(slots)<2:continue
            P=[[p for p in range(3,256,2) if p%8==r and p**e<256
                and all(p%q for q in range(2,isqrt(p)+1))] for r,e,w in slots]
            for p,q in product(*P):
                if p==q:continue
                if '1' in slots[0][2] and pow(-2*p,(q-1)//2,q)!=1:continue
                if '1' in slots[1][2] and pow(-2*q,(p-1)//2,p)!=1:continue
                pairs.add(tuple(sorted((p**slots[0][1],q**slots[1][1]))))
    return sorted(pairs)


if __name__=='__main__':
    print(patterns())
