# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact log margins for the variable-scale packing argument; synthetic fibers
realize a common input lift and distinct Pell approximants, without a prefix."""
from fractions import Fraction as F
from math import gcd,isqrt,lcm
if not __debug__:raise RuntimeError
eps=F(1,10**14)
assert (1+eps)/(F(149,100)**16-(1+eps))<F(3,1000)
m=F(1009,1000);err=F(1,10000);low=F(499,1000);top=F(1003,1000)
high=(m+err)/2
assert high<F(505,1000)
z=4*low-3*err-m
assert z>F(986,1000) and z+low-m>F(475,1000)
assert max(2*high-z,top-2*low)+err<F(475,1000)
print('min third',z,'required overlap',z+low-m,'nonzero 2:1 cost',max(2*high-z,top-2*low)+err)
def mul(a,b,d):
    return (a[0]*b[0]+d*a[1]*b[1],a[1]*b[0]+a[0]*b[1])
count=zero=common=0
for d,a,b in ((2,3,2),(3,2,1),(5,9,4),(6,5,2),(7,8,3),(10,19,6)):
    rows=[]
    for s0,t0 in ((0,1),(1,1),(1,2)):
        s,t=s0,t0
        for i in range(8):
            s,t=mul((s,t),(a,b),d)
            Z=d*t*t-s*s
            assert Z>0 and gcd(s,t)==1
            w=mul((s,t),(s,t),d)
            rows.append((s,Z,w))
    for s,z,w in rows:
        for S,Z,W in rows:
            if s==S and z==Z:continue
            for power in (1,2):
                L=w if power==1 else mul(w,w,d)
                x,y=[l*Z-r*z**power for l,r in zip(L,W)]
                norm=x*x-d*y*y
                assert norm<=0 and norm%gcd(s,S)**2==0
                if norm==0:zero+=1
                common+=gcd(s,S)>1;count+=1
assert common and zero
print('cleared norms, common nontrivial divisors, zeros',count,common,zero)
