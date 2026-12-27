# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import isqrt
if not __debug__:raise RuntimeError
checks=bad=blocked=0
for p in range(11,180):
    if any(p%d==0 for d in range(2,isqrt(p)+1)): continue
    sq={i*i%p for i in range(p)}
    for j in range(2,min(7,(p-3)//3)):
        # use actual height equation stepwise, not the F-polynomial
        B=-3*j;T=set()
        for x in range(p):
            den=(B*x-B-3)*x%p
            for a in range(B+3,0,3):
                z=(den+a+3)*pow(a,-1,p)%p
                den=den*z%p
            if (den+3)%p==0:T.add(x)
        assert len(T)<=2**j and {1,(-pow(j,-1,p))%p}<=T
        if j==2 and -7%p not in sq:assert len(T)==2
        if any((j*x-j+1)%p==0 or (j*j-(3-4*j)*(j*x-j+1))%p==0 for x in T):
            bad+=1;continue
        forbidden=0
        for h in range(p):
            s=h*h+h+1
            test=all((j*j-4*(s-j)*(j*x-j+1))%p not in sq for x in T)
            real=any(((B+3*s)*P*P-B*P+B+3)*pow(B,-1,p)%p in T for P in range(p))
            assert not (test and real)
            if s%p!=j%p:assert test!=real
            if j==2 and -7%p not in sq:
                assert test==((3-s)%p not in sq and (2*s-3)%p not in sq)
            forbidden+=test;checks+=1
        blocked+=forbidden
        assert abs(forbidden-p/2**len(T))<=2*len(T)*(p**0.5+1)
print('tested p,j,h; forbidden; exceptional p,j removed',checks,blocked,bad)
