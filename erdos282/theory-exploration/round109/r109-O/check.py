# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Direct strict integer and Fraction tests of the doubling comparison, not a stopping test."""
from math import gcd
from fractions import Fraction as Q
from collections import Counter

def odd_digit(x):
    assert x>0
    q=-(-x.denominator//x.numerator)
    return q if q%2 else q+1

def fold(x):
    start=x;out=Q(0);scale=1;length=0
    while x:
        a=x.numerator
        if a%2:
            n=odd_digit(x)
            x-=Q(1,n);out+=Q(scale,n)
        x/=2;scale*=2;length+=1
        assert x.denominator%2 and x.numerator<a
    assert out==start and length<=start.numerator

def run(B=401):
    shape=Counter();filters=Counter()
    for b in range(7,B+1,2):
        for a in range(1,b//6+1):
            if gcd(a,b)!=1:continue
            u=Q(a,b)
            if a<=8:fold(u)
            n=odd_digit(u);v=u-Q(1,n)
            h=a*n-b
            assert 0<=h<2*a and h!=a
            m=odd_digit(2*u);y=2*u-Q(1,m)
            s=odd_digit(y);z=(y-Q(1,s))/2
            c=2*m-n
            assert c==(1 if n%4==1 else 3 if h<a else -1)
            r=c*a+h;R=(-a*m*m)%r;H=gcd(R,b*m*s)
            assert r==2*a*m-b and 0<r<4*a
            assert y==Q(r,b*m) and z==Q(R,b*m*s)
            assert H%gcd(r,b*m)==0
            shape[c]+=1
            D=m*n
            if c==1 or c==3 and D%3==0:
                E=D//c
                j=E*E*v//(1+2*E*v)
                assert s==E-2*j and z==v-Q(j,E*s)
                if c==1:assert j==m*m*h//(a+h)
                if j==0:assert z==v
            if z.numerator>=a and y.numerator>a:
                assert H in (1,3) and c!=-1
                if c==1:
                    assert H==1 and h>0 and j>=1
                if c==3 and D%3==0:assert j>=1 or z==v
                filters[c]+=1
    return shape,filters
if __name__=='__main__':
    print('three exact branches, then surviving arithmetic tests:',run())
