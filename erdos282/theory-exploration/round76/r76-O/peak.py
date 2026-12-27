# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError
def jac(a,b):
    assert b%2==1
    a%=b;t=1
    while a:
        while a%2==0:
            if b%8 in (3,5):t=-t
            a//=2
        if a%4==b%4==3:t=-t
        a,b=b%a,a
    return t if b==1 else 0
def odd(n):return n//(n&-n)
counts=Counter();samples=[]
for h in range(-45,46):
    if abs(h)<5:continue
    s=h*h+h+1
    for B in range(1000,20000):
        if B%3!=(s+1)%3 or gcd(B,s)!=1 or gcd(h,B+3)!=1:continue
        A=B+3*s
        if A%2==0 and (s%4!=1 or A%4==0 and s%8!=5):continue
        if B%2==0 and (s%4!=3 or B%4==0 and s%8!=7):continue
        if jac(B,odd(A))!=1 or jac(-3*A,odd(B))!=1:continue
        counts[s%8,B%8,B%3]+=1
        if len(samples)<3:samples.append((h,A,B))
print('residue menu, examples',sorted(counts.items()),samples)
