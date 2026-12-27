# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Group initial triples by primitive Pell norm root, with actual square multiplier removed."""
from math import isqrt,gcd
from collections import Counter,defaultdict
if not __debug__:raise RuntimeError()
def kernel(n):
    t=1
    for j in range(2,isqrt(n)+1):
        while n%(j*j)==0:n//=j*j;t*=j
    return n,t
stats=Counter();groups=defaultdict(list)
for q in range(17,2400):
    for a in range(1,(q-1)//16+1):
        if gcd(q,a)!=1:continue
        n=isqrt((q-1)//a)+1
        u=a*n*n-q
        if u==0:continue
        m=isqrt((q*n*n-1)//u)+1
        d=u*m*m-q*n*n
        if not d:continue
        l=isqrt((q*n*n*m*m-1)//d)+1
        assert a**4*u**2*d*l**4<=(4*q)**8
        h=u*u-4*a*d
        if not h:
            stats['D']+=1;assert a==1 and isqrt(u)**2==u
            continue
        D,c=kernel(a*u);x=2*a*n*n-u;y=2*c*m
        assert x*x-D*y*y==h
        g=gcd(x,y);x//=g;y//=g
        H=abs(h)//(g*g)
        assert gcd(y,H)==1
        r=x*pow(y,-1,H)%H
        assert (r*r-D)%H==0
        stats['square' if D==1 else 'nonsquare']+=1
        groups[a,u,d,g,r].append((x,y))
for (a,u,d,g,r),points in groups.items():
    if len(points)<2:continue
    D,c=kernel(a*u)
    H=abs(u*u-4*a*d)//(g*g)
    (x,y)=min(points)
    for X,Y in sorted(points)[1:]:
        assert (X*x-D*Y*y)%H==0 and (x*Y-y*X)%H==0
        assert abs(X*x-D*Y*y)>=2*H and D!=1
        stats['unit']+=1
print(stats,'groups',len(groups))
