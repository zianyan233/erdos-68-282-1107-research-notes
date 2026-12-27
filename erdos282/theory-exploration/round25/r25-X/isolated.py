# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""First D at r with gap 2h; verify next D by the exact defect."""
from math import gcd,isqrt
cases=0; hits=[]
for h in range(2,120):
    for r in range(2*h*h+1,2*h*h+10001):
        if r*r%(2*h):continue
        n=r*r//(2*h)-h
        if (2*n*n-h*h)%(2*h)==0:continue
        q=h//gcd(n*n,h)
        m=(2*n*n-h*h+2*h-1)//(2*h)
        v=(2*m*h-2*n*n+h*h)*q//h
        A=4*q*v*m+(h*q-v)*(h*q+v)
        assert A==4*((m*m+n*n)*q*q-(n*n*q//h)**2)
        assert 0<A<4*q*q*(2*m-1)
        cases+=1
        H=isqrt(A)//(2*q)
        if H%2==0 and A==4*q*q*H*H and m*m%H==0:
            hits.append((h,r,H,m))
print('first non-D after D, next D',cases,len(hits),hits[:3])
