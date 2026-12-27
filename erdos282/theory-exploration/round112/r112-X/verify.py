# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact identities and ordinary samples, not terminal-height statistics."""
from fractions import Fraction as F
from math import isqrt
from packet import den, primitive

packets=[
    ([(2,(6,),4),(3,(1,6),1)],{2:4,3:9,6:-36}),
    ([(2,(6,),4),(3,(2,3),1),(6,(4,8),16),(12,(1,2,3,4,6,8),8)],{2:4,3:9,4:-8,6:-40,8:-24}),
    ([(2,(6,),4),(3,(2,3),1),(10,(3,4,6,12),16),(16,(1,2,3,4,6,8,12),8)],{2:4,3:9,4:-8,6:-56,8:8,12:-8})
]


def ev(poly,t):
    a=0
    for x in poly:a=a*t+x
    return a


def denominator(s,t):
    a=1
    for j in s:a*=ev(primitive(j),t)
    return a


def check(P):
    terms,freq=P
    # All denominators divide T_24-2, so 25 samples suffice.
    for t in range(3,28):
        lhs=sum(F(c,denominator(s,t)) for deg,s,c in terms)
        rhs=sum(F(c,ev(den(d),t)) for d,c in freq.items())
        assert lhs==rhs
    assert freq[3]>0
    for d,c in freq.items():
        if c>=0:continue
        # If d*m'=3*m then deg*m'/(2*m)=3*deg/(2*d).
        assert any(4*d<9*deg and deg<d for deg,s,a in terms)


def sample(P,t):
    roots=[]
    for deg,s,c in P[0]:
        n=F(4*denominator(s,t),c)
        assert n.denominator==1
        u=isqrt(n.numerator)
        assert u*u==n
        roots.append(u)
    r=F()
    for n in reversed(roots):
        r+=F(1,n*n)
        assert F(1,n*n)<=r<F(1,(n-1)**2)
    print('ordinary packet',len(roots),'T',t,'roots',roots)


if __name__=='__main__':
    for p,t in zip(packets,[27,34,34]):
        check(p)
        sample(p,t)

