# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Reciprocal S-unit ratio injectivity by exact rational fourth powers; raw budgets."""
from math import gcd,isqrt
from fractions import Fraction as F
from itertools import permutations,product
from collections import Counter
if not __debug__:raise RuntimeError()
stats=Counter()
for t in range(10,18):
    for x,y,z in permutations(range(1,7),3):
        b,c,e=(t-i*i for i in (x,y,z))
        R=F(x-y,x-z)
        G=((c-b)/R-(e-b))/(1-R)
        assert (e-b+G)**2/(4*G)+b==t
        stats['ratio']+=1
for q in range(17,380):
    for a in range(1,(q-1)//16+1):
        if gcd(a,q)!=1:continue
        x=F(a,q);ns=[]
        for i in range(6):
            if not x:break
            y=isqrt((x.denominator-1)//x.numerator)+1
            ns.append(y);x-=F(1,y*y)
        if len(ns)<3:continue
        n,m,N=ns[:3]
        u=a*n*n-q;d=u*m*m-q*n*n
        assert (a*n)**4-a*u*(a*n)**2+a**3*d==a**3*u*m*m
        assert N**4*a**4*u*u*d*d<=(4*q)**8
        if u*u==4*a*d:
            assert a==1 and len(ns)>=4
            stats['D']+=1
        else:stats['regular']+=1
        for i in range(2,len(ns)):
            assert ns[i]**8*(a**4*u*u*d)**(2**(i-1))<=(4*q)**(8*2**(i-1))
            stats['normalized']+=1
print(stats)
