# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import gcd,isqrt
if not __debug__:raise RuntimeError
def sqrootpart(k):
    i=2;b=1
    while i*i<=k:
        while k%(i*i)==0:b*=i;k//=i*i
        i+=1
    return b
cuts=[0]*5;hits=[]
for r in (1,2):
    for p in range(r+1,289//r**5+1):
        if gcd(p,r)>1:continue
        Z=p*p+2*r*r;H=Z+r*r
        if r**5*p**3*H>=128*Z**2:continue
        for d in range(1,Z+1):
            if Z%d:continue
            a=1
            while r**5*p**3*H*a<128*d*d:
                l=a*d;a+=1
                if gcd(l,Z)!=d or l*r**9>=2*Z:continue
                cuts[0]+=1
                f=l*r**5*H;g=l*r**3*(Z+2*r*r)*(Z-r*r);u=l*p*(Z+2*r*r)*(Z-r*r)*H
                if f%4 or g%8 or u%16:continue
                n=f//4;m=g//8;N=u//16
                if n<5:continue
                cuts[1]+=1
                R=sum(F(1,x*x) for x in (n,m,N))
                if R*(n-1)**2>=1 or (R-F(1,n*n))*(m-1)**2>=1:continue
                cuts[2]+=1
                h=sqrootpart(R.denominator)
                if h**3>=4*n*n:continue
                cuts[3]+=1
                if h<2 or (h-1)**2*(R+F(1,h*h))>=1:continue
                cuts[4]+=1
                if sqrootpart((R+F(1,h*h)).denominator)==1:hits.append((p,r,l,h,n,m,N))
print('cuts',cuts,'hits',hits)
