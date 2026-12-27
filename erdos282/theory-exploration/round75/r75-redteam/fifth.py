# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd,prod
from fractions import Fraction as F
from itertools import combinations
if not __debug__:raise RuntimeError
def mul(a,b):
    v=[F(0)]*(len(a)+len(b)-1)
    for j,x in enumerate(a):
        for k,y in enumerate(b):v[j+k]+=x*y
    return v
count=bad=0
for V in (1,2,3,5,11):
    for b in [F(1),F(1,3),F(2),F(4,9)]:
        for R in combinations([F(x,y) for x in (-3,-2,-1,1,2,3) for y in (1,5)],4):
            lhs=[F(1)]
            for r in R:lhs=mul(lhs,[b+V*r*r,2*V*r])
            rhs=mul([-b,0,V],[-b,0,V])
            assert lhs!=[x*lhs[-1]/rhs[-1] for x in rhs]
            assert all(t.denominator==1 for t in
                       [v*b.denominator**4*prod(r.denominator**2 for r in R) for v in lhs])
            count+=1
# repeated shifts can make the identity exact: b=V=1, shifts +-1 twice each
left=[1]
for r in (-1,-1,1,1):left=mul(left,[2,2*r])
assert left==[16,0,-32,0,16]
# Direct computation of small least clearers and eligible roots without constructing terminal pairs.
from math import isqrt
rows=0
for W in range(1,125):
    for V in range(1,min(90,W*W)):
        if any(t*t*V%(W*W)==0 for t in range(1,W)):continue
        candidates={}
        for q in range(1,25):
            M=W*q;n=isqrt(M*M//V)+1
            z2=n*n*V-M*M;z=isqrt(z2)
            if z*z!=z2 or M*n%z or (n-1)**2*V==M*M:continue
            g=gcd(M,n)
            assert (g*g*q)%z==0
            a=g*g*q//z
            x=F(n,q)
            assert V*x*x-W*W==F(g**4,a*a)
            candidates[x]=(q,n,g,a)
            rows+=1
        for x,y in combinations(candidates,2):
            q,n,g,a=candidates[x];r,m,h,c=candidates[y]
            assert 0<abs(m*q-n*r)<max(q,r)
            assert W*q*r*gcd(g,h)%(g*h)==0
print('nonproportional quartics, direct terminal rows',count,rows)
