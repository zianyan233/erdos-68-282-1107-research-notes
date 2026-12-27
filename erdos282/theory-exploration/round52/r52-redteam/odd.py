# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independently recheck simultaneous losses and the rational rescue by forward rows."""
from fractions import Fraction as F
from math import isqrt,prod
from collections import Counter
if not __debug__:raise RuntimeError()
def red(x):
    for i in range(2,isqrt(abs(x))+1):
        if not x%(i*i):return red(x//(i*i))
    return x
for r in (5,6):
    # enumerate odd subproducts including positive B, not sign vectors
    L=[-i*(3*i+4) for i in range(1,r)]
    for bits in range(1<<(r-1)):
        c=red(prod(n for i,n in enumerate(L) if bits>>i&1))
        for p in [256,243,125,343]:
            S={x*x%p for x in range(p)}
            admissible=False
            for w in S:
                t=(3+21*w)%p
                if (4*t-3)%p not in S or (2*t-3-3*(1+14*w))%p or (1+14*w)%p not in S:continue
                B=r*(4*t-3*r);A=r*(r+4)-4*t
                if (B*c*(A if bits.bit_count()%2 else 1))%p in S:admissible=True;break
            if not admissible:break
        else:raise AssertionError((r,c))
    print('all odd relations obstructed at',r)
def sq(x):return x>=0 and isqrt(x)**2==x
stats=Counter()
for v in (1,3):
    for b in range(65,143,2):
        d=v*((b*b+3)//4);h=d-v
        A=v*v-4*v*h
        assert d>1000 and v*v+4*v*h==(v*b)**2
        for e in (d,9*d,25*d,49*d):
            l=h+e
            a=2*v*(1+b);c=2*v*(1-b)
            U,V=h*h+l*a,h*h+l*c
            assert (h*h+h*a)*(h*h+h*c)!=0
            p2=A*a*c;p1=A*((h*h+h*a)*c+(h*h+h*c)*a)
            p0=A*(h*h+h*a)*(h*h+h*c)
            assert p2*e**2+p1*e+p0==A*U*V
            assert p1*p1-4*p2*p0 and p2
            stats['no odd relation' if not any(map(sq,[U,V,A*U*V])) else 'exception']+=1
            for p in (7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67):
                if h*l*A*U*V*b%p==0:continue
                S={z*z%p for z in range(p)}
                if A%p in S:continue
                out=set()
                for z in range(1,p):
                    x=z*(z+h)*pow(l,-1,p)%p
                    y=x*(x-v)*pow(h,-1,p)%p
                    out.add(-y*y*pow(v,-1,p)%p)
                ok=((-v)%p in out)
                assert ok==(U%p in S or V%p in S)
                stats['possible' if ok else 'excluded']+=1
print(stats)
assert stats['excluded']>10
costs=[F(13,24),F(3,4),F(9,16),F(4,7),F(11,20),F(5,6),F(3,5),F(7,12),F(9,16),F(139,256)]
assert min(costs)==F(13,24)
