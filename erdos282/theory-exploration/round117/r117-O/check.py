# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent raw-integer descent checker. It does not assume either orbit actually infinite."""
from fractions import Fraction as F
from math import gcd
if not __debug__:raise RuntimeError

def ceil(x):return -(-x.numerator//x.denominator)

def doubled(x,M):
    y=2*x
    assert y<F(2,M) and not y.numerator%2
    assert 0<=ceil(1/y)-1/y<F(1,2)
    return y

def strip(x):
    n=ceil(1/x)
    if not n%2:n+=1
    assert 5<=n and F(1,n)<=x<F(1,n-2)
    return x-F(1,n),n

def certify(a,b,M):
    assert a>1 and b%2 and gcd(a,b)==1
    u=F(a,b)
    assert u<F(1,4*M**4)
    m=ceil(1/u)
    k=(m&-m).bit_length()-1;c=m>>k
    x=u
    if c>=M:
        for _ in range(k):x=doubled(x,M)
        x,digit=strip(x)
        assert digit==c
        tag=0
    else:
        j=0
        while (m>>j)>=2*M:
            x=doubled(x,M);j+=1
        x,digit=strip(x)
        assert digit==(m>>j)+1
        for _ in range(k-j):x=doubled(x,M)
        x,digit=strip(x)
        assert digit==c*((m>>j)+1)
        tag=1+(c==1)
    assert x==F(m*a-b,b*c) and 0<x<u and x.numerator<a
    return tag

counts=[0]*3
for M in [7,8,15,63]:
    for k in [0,1,2,5,12,31,63,96]:
        for c in [1,3,5,7,13,17,65,4*M**4+1]:
            m=(1<<k)*c
            if m<=4*M**4+1:continue
            for a in range(2,39):
                for d in (1,2,a//2,a-1):
                    b=m*a-d
                    if 0<d<a and b%2 and gcd(b,a)==1:
                        counts[certify(a,b,M)]+=1
print('ordinary / small odd part / pure power of two:',counts)
assert min(counts)>0
