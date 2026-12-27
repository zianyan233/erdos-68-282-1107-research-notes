# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Two shared multiples of P: determinant test before any statistical argument."""
from math import isqrt,gcd
from itertools import combinations
from collections import Counter,defaultdict
if not __debug__:raise RuntimeError()
def prime(p):return all(p%i for i in range(2,isqrt(p)+1))
C=Counter()
for P,D in [(1009,96),(4001,180),(10007,290),(32771,360)]:
    assert prime(P)
    U=P//8
    buckets=defaultdict(list)
    for Q in range(2*P+1,4*P,2):
        if not prime(Q):continue
        v=next(v for v in range(pow(Q,-1,P),3*P,P) if v*Q%3==2)
        for d in range(D+(2-D)%3,2*D+1,3):
            j=1+d*v//(3*P)
            k=3*j*P-d*v
            X=k*Q+d
            if P*P<=2*X<4*P*P:
                assert X%P==0
                buckets[X].append((Q,d,k,j,v))
    pairs=defaultdict(list)
    for X,rows in buckets.items():
        for (q,d,k,j,v),(r,e,l,i,w) in combinations(rows,2):
            if r-q>U:continue
            c=k-l
            assert k*(r-q)==c*r+d-e and (c*q*r+d*r-e*q)%P==0
            pairs[q,r].append((d,e,j,i,c,w))
    for (q,r),hits in pairs.items():
        C['pairs']+=1
        for (d,e,j,i,c,w),(a,b,t,u,h,_) in combinations(hits,2):
            A=e*a-b*d;B=c*a-h*d
            assert (A*w-B)%P==0
            if A==0:
                assert B==0 and j*a==t*d and i*b==u*e
                C['parallel']+=1
            else:
                C['nonzero determinant']+=1
                assert abs(A)<4*D*D and abs(B)<=4*D*U
print(C)
