# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact finite checks of R89-O. No logs or floating point used."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd,prod


@lru_cache(None)
def sq(m):
    return {t*t%m for t in range(m) if gcd(t,m)==1}


def fours():
    turns=0
    for x in (3,27,75):
        for t in (3,27,75,147,243,363):
            if 16*x<=t:continue
            for z in range(3,4*x,2):
                Y=[y for y in range(2,2*x,2) if z<2*y and -x*z%(2*y) in sq(2*y)]
                W=[w for w in range(2,2*z,2) if t<2*w and -t*z%(2*w) in sq(2*w)]
                for y in Y:
                    for w in W:
                        if -y*w%z not in sq(z):continue
                        assert y%3==w%3!=0 and z%3!=0
                        for b in range(3):
                            c=b*(b+z)*pow(y,-1,3)%3
                            assert c*(c+w)%3==0
                        turns+=1
    assert turns>0
    print('separate turns survive but denominator fails',turns)


def debt():
    n=0
    for x in range(2,70):
        for b in range(3*x+1,1800):
            if b%2==0 or gcd(b,x)>1:continue
            d=(b-1)//x+1
            d+=1-d%2
            r=x*d-b
            g=gcd(r,b*b)
            if g not in (1,3):continue
            if g==3:
                n+=1
                assert b%3==0
            if b%3==0:assert (b*d//g)%3==0
    assert n
    print('actual fee-three rows',n)


def mr(r):
    k=1
    while 7**(k+2)<=r:k+=2
    return k


def upper(r,B):
    # Round the relative length upwards, by exact integer powers.
    M=1024
    def ok(j):
        if B:return (3*r)**M<=16**M*r**(2*j)
        return 7**(M*mr(r))<=4**(M*mr(r))*r**(4*j)
    lo,hi=-1,M
    while hi-lo>1:
        j=(hi+lo)//2
        if ok(j):hi=j
        else:lo=j
    return F(hi,M)


def synchronized(T,r,B):
    if B:
        p=r
        while p<T:
            if 16*p>=3*T:return False
            p*=r*r
        return 3*p>16*T
    k=mr(r)
    a=T**k;b=1
    while b<a:
        if 4**k*a*a<7**k*b*b:return True
        b*=r*r
    return 4**k*b*b<7**k*a*a


def check(T,r,B):
    p=1
    a=0
    while p<6*T:
        if not B and T*T<28*p*p and p*p<28*T*T:
            if a%2:
                assert r==5 and any(4*s*s<7*T*T and 4*T*T<7*s*s for s in (p//5,p*5))
            else:assert 4*p*p<7*T*T and 4*T*T<7*p*p
        if B and a%2:assert 16*p<=3*T or 3*p>=16*T
        p*=r;a+=1


def pack():
    for B,R in ((False,(5,)),(False,(11,)),(False,(5,17)),(False,(401,2371)),
                (True,(7,)),(True,(11,19)),(True,(31,47,127)),(True,(127,211,503,10007))):
        n=280
        count=0
        for j in range(1,n+1):
            T=9**j
            if all(synchronized(T,r,B) for r in R):
                count+=1
                for r in R:check(T,r,B)
        rhs=prod(upper(r,B) for r in R)*(n+1)-1
        assert count>=rhs
        print('AB'[B],R,'synchronized',count,'lower target rounded upward',-(-rhs.numerator//rhs.denominator))


if __name__=='__main__':
    fours()
    debt()
    pack()
