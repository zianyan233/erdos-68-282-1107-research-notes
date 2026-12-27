# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


from fractions import Fraction as Q
from math import isqrt
from itertools import product


def root(r):
    return 1+isqrt((r.denominator-1)//r.numerator)


def true_doublings():
    tests=0
    for s,k0 in product(range(1,10),range(7,15)):
        h=2**s
        k=h+k0
        n=h*k
        r=Q(1,n*n-h*h)
        for i in range(s):
            assert root(r)==n
            assert 0<n*n-1/r==h*h and h%2==0
            r-=Q(1,n*n)
            nxt=Q(n*n,h)-Q(h,2)
            assert nxt.denominator==1 and nxt==root(r)
            n=int(nxt)
            h//=2
            k=2*k*k-1
            assert n==h*k and n*n-1/r==h*h
            tests+=1
    print("actual exact Dbl steps",tests)


def pair_not_enough():
    tests=0
    for z in range(1001,2001,2):
        n,m,k=3*z,z*z-4,z**3-(33*z-1)//2
        r=Q(1,9*z*z-81)
        assert root(r)==n and n*n-1/r==81
        assert Q(n*n,9)-Q(9,2)!=m
        r-=Q(1,n*n)
        assert root(r)==m and r==Q(1,z*z*(z*z-9))
        r-=Q(1,m*m)
        assert r==Q(z*z+16,z*z*(z*z-9)*(z*z-4)**2)
        assert root(r)==k
        tests+=1
    # z^2+16 is coprime as a polynomial to all three denominator factors:
    assert all(-16-j!=0 for j in (0,9,4))
    print("two full but non-Dbl triples",tests,"denominator degrees 2,4,8")


def degree_charges():
    count=0
    for ds in product((1,2,3),repeat=3):
        for hs in product(range(2,9),repeat=4):
            terms=[Q(v*b,2*a) for v,a,b in zip(ds,hs,hs[1:])]
            if max(terms)>1: continue
            u=sum(t<1 for t in terms)
            assert terms[0]*terms[1]*terms[2]<=Q(15,16)**u
            assert terms[0]*terms[1]*terms[2]==Q(ds[0]*ds[1]*ds[2]*hs[-1],8*hs[0])
            count+=1
    print("valid bounded degree paths",count)


if __name__=="__main__":
    assert __debug__
    true_doublings()
    pair_not_enough()
    degree_charges()

