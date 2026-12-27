# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Local counterexamples to stronger assertions, and a direct decomposition check on actual prefixes."""
from math import isqrt,gcd
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def v(n,p):
    assert n
    a=0
    while n%p==0:n//=p;a+=1
    return a
def order(x,p):return v(x.numerator,p)-v(x.denominator,p)
def nonsquare(x,p):return pow(x,(p-1)//2,p)==p-1
# Two blocks with square units already have nonsquare sum at p=3.
assert (F(1,9)+F(1,9))*9==2 and nonsquare(2,3)
# Conversely: S=3+27 has order one, ratio class 1, and (-1/3)=-1.
assert v(3+27,3)==1 and nonsquare(-1,3) and v(27,3)==3
primes=[p for p in range(3,100,2) if all(p%i for i in range(2,isqrt(p)+1))]
for q in [31,45,73,127,181]:
    for a in range(1,16*q//25):
        if gcd(a,q)!=1:continue
        s=F(a,q)
        P=[]
        while s:
            ps=[p for p in primes if q%p and all(n%p for n in P) and order(s,p)==1]
            for p in ps:
                C['positive order witnesses']+=1
                for t in range(1,41):
                    if not nonsquare(-t,p):continue
                    for b in (1,p,F(1,p),F(3,5)):
                        V=s/(1+t*b*b);U=s-V
                        i=order(U,p);j=order(V,p)
                        assert i%2==j%2==1 and min(i,j)==1 and U/V==t*b*b
                        C['pairs']+=1;C['unequal']+=int(i!=j)
            n=max((P[-1] if P else 0)+1,1+isqrt((s.denominator-1)//s.numerator))
            if n>q*q:break
            P.append(n);s-=F(1,n*n)
assert C['unequal']>0
print(C)
