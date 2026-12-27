# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Jacobi and parity graph. Evaluate only complete modular periods for stated gaps."""
from gap import path
from functools import lru_cache
from math import gcd,lcm
def jac(a,b):
    s=1
    a%=b
    while a:
        while not a%2:
            a//=2
            if b%8 in (3,5):s=-s
        if a%4==b%4==3:s=-s
        a,b=b%a,a
    return s if b==1 else 0
@lru_cache(None)
def center(y,u,v):
    if (u-v)%gcd(2*y,8):return False
    return jac(u*v,y//gcd(y,8))==1 if y%8 else jac(y,abs(u*v))==1
# For 8|y we have u*v=1 mod 8, so (y_odd/|u*v|)=(y/|u*v|).
def test(d):
    start=d%3
    neg={i-j for i in range(start,d) for j in range(start,i) if (i+d)%3 and (j+d)%3 and (i-j)%2}
    period=lcm(24,*neg)
    first={}
    count=0
    for T in range(start,period,3):
        p=path(d,T,center)
        if p:
            count+=1
            if T%8 not in first:first[T%8]=(T,p)
    print(d,period,count,first)
if __name__=='__main__':
    for d in (4,5,7,8,10,11,13,14):test(d)
