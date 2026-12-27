# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact five extra terms; primality checks by trial division and word check by integer square roots."""
from math import isqrt,gcd
from fractions import Fraction as F
if not __debug__:raise RuntimeError()
def prime(n):
    return n>1 and (n==2 or n%2==1 and all(n%j for j in range(3,isqrt(n)+1,2)))
def merge(a,m,b,n):
    assert gcd(m,n)==1
    return a+m*((b-a)*pow(m,-1,n)%n),m*n
def word(x):
    ns=[]
    while x:
        n=max((ns[-1]+1 if ns else 1),isqrt((x.denominator-1)//x.numerator)+1)
        ns.append(n)
        x-=F(1,n*n)
        assert len(ns)<=8
    return ns
R=F(8,33);C=198
base=F(1,4)+R
for L in range(C+3,10000,4):
    if not prime(L):continue
    c=(C*L)**2*R
    assert c.denominator==1
    a,m=0,1
    for d in (32,81,121):
        x=next((x for x in range(1,d) if gcd(x,d)==1 and
                (x**6+x**16+L*L*(81*x*x+121*x**4+36*x**10)-c.numerator)%d==0),None)
        if x is None:break
        a,m=merge(a,m,pow(x,-1,d),d)
    else:break
else:raise AssertionError()
r=next(x for x in range(1,L) if (x*x+1)%L==0)
r+=L*(-((r*r+1)//L)*pow(2*r,-1,L)%L)
a,m=merge(a,m,r,L*L)
P=next(p for p in range(a,a+2000*m,m) if p>36*C*L**3 and prime(p))
ns=[C*P//9,C*P**2//11,C*L*P**3,C*P**5//6,C*L*P**8]
tail=sum(F(1,n*n) for n in ns)
assert all(n**3<m*m for n,m in zip(ns,ns[1:]))
for i in (0,1):
    x=i+F(1,4)+tail
    assert x.denominator==base.denominator*P**16
    assert gcd((x-base-i).denominator,C)==1
    assert (x-base-i).numerator%8==0
    assert word(x)==[1]*i+[2]+ns
print('base',base,'C',C,'helper',L,'fresh prime',P,'final-denominator digits',len(str(x.denominator)))
print('new roots',ns,'two translated exact words verified')
