# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""The lifted inverse, distinct slopes and nonzero-offset center tests."""
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
from math import gcd,isqrt
if not __debug__:raise RuntimeError()
def prime(p):return p>1 and all(p%i for i in range(2,isqrt(p)+1))
stats=Counter()
for p in (503,1009,2039,4001):
    for q in range(p+2,4*p,2):
        if not prime(q):continue
        v,=[i for i in range(pow(q,-1,p),3*p,p) if q*i%3==2]
        D=18
        hits=[]
        for d in range(D,2*D+1):
            if d%3!=2:continue
            j=1+d*v//(3*p)
            T=q*(3*j*p-d*v)
            if not 3*p*p<4*T<6*p*p:continue
            assert T%q==0 and (T+d)%p==0 and T%3==2 and (T+d)%3==1
            assert (T+d-2)%3!=(T+2)%3
            hits.append((T+d,j,d))
            stats['hit']+=1
        for (x,j,d),(y,i,b) in combinations(hits,2):
            assert abs(x-y)>3*(4*D+3)+4
            stats['equal slope' if j*b==i*d else 'distinct slope']+=1
assert stats['equal slope']>0
for p in (29,43,67):
    fixed=101
    tests=[(1,5,2),(1,5,-4),(2,11,6),(3,17,-1)]
    curves=[]
    for j,d,c in tests:
        pts={(q,v) for q in range(p) for v in range(p) if (q*(3*j*fixed-d*v)+c)%p==0}
        assert len(pts)==p-1
        curves.append(pts)
    for a,b in combinations(curves,2):
        assert len(a&b)<=1
        stats['intersections']+=1
# equal slope and offset ratio can collapse a pair, explaining the distinctness check
for q in range(1,40):
    for v in range(40):
        assert (q*(3*101-5*v)+1)*4==q*(12*101-20*v)+4
rows=[(0,F(1,2)),(1,F(139,256)),(3,F(13,8)),(2,F(3,2)),(2,F(9,8)),(F(7,4),1),(F(5,2),F(11,8)),(F(3,2),F(5,4)),(F(5,3),1),(F(3,2),F(7,8)),(F(4,3),F(3,4))]
assert min(w/a for a,w in rows if a)==F(13,24)
print(stats)
