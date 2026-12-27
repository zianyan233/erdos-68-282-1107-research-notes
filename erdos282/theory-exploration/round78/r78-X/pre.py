# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import gcd,lcm,isqrt
if not __debug__:raise RuntimeError
def sqrtpart(n):
    b=1;i=2
    while i*i<=n:
        while n%(i*i)==0:b*=i;n//=i*i
        i+=1
    return b
def cub(x):
    t=int(x**(1/3))
    while (t+1)**3<=x:t+=1
    while t**3>x:t-=1
    return t
def divs(n):
    for i in range(1,isqrt(n)+1):
        if n%i:continue
        yield i
        if i*i!=n:yield n//i
cost=[0]*5;hits=[];shared=0
for p in range(2,60):
    Z=p*p+2;J=Z+1
    for l in range(1,2*Z):
        if l*J%4 or l*(Z+2)*(Z-1)%8 or l*p*J*(Z+2)*(Z-1)%16:continue
        n=l*J//4
        R=F(16*Z**2,(l*p*J)**2*(p*p+4))
        if R*(n-1)**2>=1:continue
        cost[0]+=1
        y=l*p*J//gcd(l*p*J,4*Z)
        assert R.denominator%(y*y)==0
        b=y*sqrtpart(R.denominator//(y*y));c=R.denominator//(b*b)
        K=cub(4*n*n);H=cub(4*K*K)
        if b>H*K:continue
        cost[1]+=1
        shared+=gcd(b,c)>1
        for v in divs(b):
            if b//v>H:continue
            for u in divs(b//v):
                if b//u>K or u>=v or gcd(u,v)>1:continue
                for z in range(1,min(H*v//b,K*u//b)+1):
                    if (u*u+v*v)%z:continue
                    h=b*z//v;k=b*z//u;L=b*z
                    if h**3>=4*k*k:continue
                    cost[2]+=1
                    if (R.numerator*z*z+c*(u*u+v*v))%L:continue
                    cost[3]+=1
                    S=R+F(1,k*k);T=S+F(1,h*h)
                    if S*(k-1)**2>=1 or T*(h-1)**2>=1:continue
                    cost[4]+=1
                    if sqrtpart(T.denominator)==1:hits.append((p,l,h,k,n))
print('prefix screens, shared c,b, hits',cost,shared,hits[:8])
