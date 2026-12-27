# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test the signed congruence also with nontrivial cofactors and explicit CRT blocks."""
from math import gcd,prod,isqrt
from itertools import permutations
if not __debug__:raise RuntimeError()
hits=turns=both=0
for a in range(3,96):
    for b in range(6*a+1,20*a,2):
        if gcd(a,b)>1:continue
        A,B=a,b;dd=[];head=[a]
        for _ in range(3):
            d=1+2*((A+B-1)//(2*A))
            r=d*A-B
            if r<2 or gcd(r,B*d)>1:break
            A,B=r,B*d
            dd.append(d);head.append(r)
        if len(dd)<3:continue
        A,B,C,D=head;da,db,dc=A-B,B-C,C-D
        for p in (3,5,7,11,13,17,19):
            if dd[0]%p or C%p==0:continue
            u=dd[0]//p
            q=next((q for q in (3,5,7,11,13,17,19,23,29) if dd[1]%q==0 and q!=p),dd[1])
            if q%p==0:continue
            v=dd[1]//q
            for t in (1,2,5):
                e=next(h for h in range(-p//2,p) if (h*q+t)%p==0)
                f,rem=divmod(e*C+t*v*B,p)
                assert rem==0
                R=t*u*v
                E=R**2*db**3*(R*(da+db)-f)**2-dc*f**4
                assert E%C==0
                hits+=1;both+=int(u>1 and v>1)
                if db*dc<0 and t*v<C:
                    assert abs(E)>=C
                    turns+=1
blocks=0
for K in (2,3,4):
    for ps in permutations([5,7,11,13],K):
        M=prod(ps)
        # In modulo-M array, mark whether each run of K consecutive sites is forbidden.
        assert any(all((i+j)%p==0 for j,p in enumerate(ps)) for i in range(M))
        blocks+=1
print('signed test',hits,'both cofactors nontrivial',both,'small-t turns',turns,'CRT blocks',blocks)
assert both and turns
