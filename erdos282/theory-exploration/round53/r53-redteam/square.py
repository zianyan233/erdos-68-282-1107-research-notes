# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Evaluate weighted sums by reduced fractions vs scaled monic coordinates."""
from fractions import Fraction as F
from math import isqrt,gcd
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError()
def square(n):return n>=0 and isqrt(n)**2==n
s=Counter()
def trial(x):
    a,q=x.numerator,x.denominator
    X=a*(isqrt((q-1)//a)+1)
    B=q;C=P=a;Y=a*q;D=set();history=[];terms=[];raw=[]
    for k in range(4):
        n=isqrt((x.denominator-1)//x.numerator)+1
        terms.append(F(1,n*n));history.append(P)
        x-=terms[-1]
        if not x:break
        U=P*n*n-B
        L=Y+C*U
        if not k:assert L==X**2
        raw.append((C*P,L))
        if k and P*P==4*history[-2]*U:D.add(k)
        Y*=L;B*=n*n;C*=C*P;P=U
        assert Y==C*B and x==F(C*P,Y)
        for w in product((-1,0,1,2),repeat=k+1):
            if not w[0]:continue
            h=sum(v*z for v,z in zip(w,terms))
            A=sum(v*r*(Y//l) for v,(r,l) in zip(w,raw))
            for b in (0,1,-1):
                z=(h+b*x)/w[0]
                f=w[0]*Y*(A+b*C*P)
                assert f==(Y*w[0])**2*z
                ok=square(z.numerator*z.denominator)
                assert ok==square(f)
                s['tested']+=1
                if not ok:continue
                if b or any(w[i] and i not in D for i in range(1,len(w))):
                    m=isqrt((x.denominator-1)//x.numerator)+1
                    r=192*2**k
                    assert q*m**192<=(8*q)**r*max(map(abs,w))**(r//4)
                    s['charged']+=1
                elif any(w[1:]):s['D']+=1
                else:s['single']+=1
for q in range(17,101):
    for a in range(1,(q-1)//16+1):
        if gcd(a,q)==1:trial(F(a,q))
for h in (2,4,8):trial(F(1,(h*h+h)**2-h*h))
print(s)
assert min(s['D'],s['single'],s['charged'])>0
