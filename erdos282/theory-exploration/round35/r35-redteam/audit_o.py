# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Short barrier, local costs, constants and a surviving numerical relaxation."""
from fractions import Fraction as F
from math import gcd,isqrt
from itertools import combinations
if not __debug__:raise RuntimeError()
ps=[i for i in range(5,502,2) if all(i%d for d in range(2,isqrt(i)+1))]
cnt=[0,0]
for p,q in combinations(ps,2):
    # first orientation, X a multiple of p
    x=(-pow(p,-1,q)%q)*p
    while x%3!=1:x+=p*q
    x=min(x,3*p*q-1-x)
    h=x if x<=p*q else 3*p*q-2*x-2
    cnt[int(x>p*q)]+=1
    assert p<=h<=p*q
    for a in range(h-3,h):
        for v in (1,3):
            if a+v>=h:assert gcd(a+v,p*q)>1 or gcd(a,a+v)>1
print('CRT by orientation type',cnt)
cases=0
for a in range(2,90):
    for b in range(4*a+1,25*a,2):
        if gcd(a,b)>1:continue
        d=b//a+1
        if d%2==0:d+=1
        r=a*d-b;g=gcd(r,b*d);x=r//g;y=b*d//g
        assert (x==1 or g<a) and r<2*a and gcd(a,x)==1
        for p in [3,5,7,11,13]:
            h=p
            while b%h==0:
                if y%h:assert g%(p*h)==0 and d%p==0
                h*=p
        if x>1:
            e=y//x+1
            if e%2==0:e+=1
            assert 2*e>d*d-2*d and e*g*x<d*d*a
        cases+=1
print('actual reductions',cases)
D=F(91,20);floor=F(218,1000);factor=F(101,100)
assert 1/floor**2<25 and factor/floor<5 and 2/floor<10
assert factor/3<9*floor/2 and 2*factor/9<3*floor/2
assert D**2<27 and 2*D**2/3<14 and 4*D**2/27<4
assert 3*13*4*13**2+6==26370
assert [u for u in range(4,14,1) if gcd(u,6)==1]==[5,7,11,13]
# Limiting inequalities are not contradictory just from the cofactor recursion.
c=F(3,4);a=[c,F(1,3)]+[F(2,9)]*len(ps)
u=[1,3]+ps
for i in range(len(u)-1):
    g=3 if i==1 else 1
    assert c*u[i+1]*g*a[i+1]<=u[i]**2*a[i]
print('cofactor-only limiting relaxation persists through',u[-1])
