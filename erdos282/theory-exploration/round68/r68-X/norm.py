# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact norm divisibility using two halvings to realize a same-class triple.
The examples do not claim to meet the light-lift and slow-growth conditions."""
from fractions import Fraction as F
from math import gcd,lcm,isqrt
if not __debug__:raise RuntimeError
def mul(a,b,d):return a[0]*b[0]+d*a[1]*b[1],a[1]*b[0]+a[0]*b[1]
def power(a,l,d):
    y=(1,0)
    for _ in range(l):y=mul(y,a,d)
    return y
nonsmall=0;rows=0
for h in (4,8,12,16,24,32):
    for k in range(h+5,h+55):
        n=h*k;q=n*n-h*h;d=k*k-1;R=F(1,q)
        for M in (q,q*n,2*q):
            T=R;data=[]
            for j in range(3):
                r=1+isqrt((T.denominator-1)//T.numerator)
                V=M*M*T
                assert V.denominator==1 and V%d==0
                b=isqrt(V//d);assert b*b*d==V
                s=M//gcd(M,r);t=r//gcd(M,r)
                U=int(V)*t*t-s*s
                assert U>0
                data.append((s,t,U,mul((s,t*b),(s,t*b),d)))
                T-=F(1,r*r);M=lcm(M,r)
                assert M*M*T==U
            for i,l,a in ((0,9,4),(1,3,2)):
                s,t,U,u=data[i];S,_,W,v=data[2]
                J=gcd(t,S)
                P=power(u,l,d);Q=power(v,a,d)
                x,y=[p*W**a+q0*U**l for p,q0 in zip(P,Q)]
                assert x%J==y%J==0
                assert x*x-d*y*y>0 and (x*x-d*y*y)%(J*J)==0
                rows+=1;nonsmall+=J>1
print('exact quadratic norms, nonunit gcd',rows,nonsmall)
assert nonsmall>0
