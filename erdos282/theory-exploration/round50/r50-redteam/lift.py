# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Lift helper residues while checking the original scaled reciprocal squares."""
from itertools import product
from math import isqrt
if not __debug__:raise RuntimeError()
def check(y,L,D,m):
    return (sum((c*pow(L,k,m)*pow(y,e,m))**2 for c,k,e in
        [(9,1,1),(11,1,2),(1,0,3),(6,1,5),(1,0,8)])-D*L*L)%m==0
count=0
for p in range(3,301,2):
    if any(p%j==0 for j in range(2,isqrt(p)+1)):continue
    y,L=next((u,v) for u in range(1,p) for v in range(1,p) if check(u,v,0,p))
    for D in [0,p,3*p,p**4,p*(p+1)]:
        l=L;m=p
        for _ in range(5):
            candidates=[l+j*m for j in range(p) if check(y,l+j*m,D,m*p)]
            assert len(candidates)==1
            l,=candidates
            m*=p;count+=1
for D in range(0,4096,16):
    l=1
    for j in range(3,25):
        l=next(u for u in (l,l+2**(j-1)) if check(1,u,D,2**(j+2)))
        assert l%4==1;count+=1
for n in range(1,6):
    choices=[w for w in product((0,1,4),repeat=n) if 1 in w and not sum(w)%8]
    assert bool(choices)==(n==5)
    if n==5:assert all(sorted(w)==[1,1,1,1,4] for w in choices)
print('exact helper digits',count,'first possible length 5, binary profiles',len(choices))
