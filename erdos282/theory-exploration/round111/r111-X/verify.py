# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check exact modular transfer over small integral states, and asymptotic constants over the reals."""
from decimal import Decimal as Z, getcontext
from math import isqrt
getcontext().prec = 1800


def constants(c,h):
    p=4*h*(c+1)
    q=4*c*h*h-(c-1)*(c+1)**2
    r=c*h*(c+1)*(c+3)
    d=c*((c+1)**2+2*c*h*h)
    return p,q,r,d


def integers():
    ct=0
    for c in range(1,10):
        for u in range(1,50):
            for n in range(1,140):
                vv=c*n*n-2*u*n-c-1
                if vv<=0 or (v:=isqrt(vv))**2!=vv:
                    continue
                for h in range(1,15):
                    if (u*n*n+n-h)%v:
                        continue
                    p,q,r,d=constants(c,h)
                    assert (p*u*u+q*u+r-d*n)%v==0
                    ct+=1
    print('exact integral transfers',ct)


def check(c,h):
    u,n=Z(1300),Z(14000)
    p,q,r,d=constants(c,h)
    s=Z(c).sqrt()
    U,N,K=[],[],[]
    for i in range(14):
        v=(c*n*n-2*u*n-c-1).sqrt()
        m=(u*n*n+n-h)/(h*v)
        k=(p*u*u+q*u+r-d*n)/v
        U.append(u)
        N.append(n)
        K.append(k)
        u,n=v,m
    errors=[]
    for i in range(9,14):
        w,l=U[i-2],N[i-2]
        a=K[i]-p*w-2*d//c+3*p*h
        b=2*K[i-2]-d
        j=c*a*a-b*b
        t=8*p*p*w**5/(c*c*l**3)
        y=j-8*p*h*(K[i-4]+d/s)
        errors.append((abs(j-t).adjusted(),abs(y).adjusted()))
    print('real asymptotic errors (base-10 orders)',(c,h), errors)
    assert max(errors[-1])<-10


if __name__=='__main__':
    integers()
    for c,h in [(1,1),(2,1),(3,2),(5,4),(8,7),(9,6),(19,4)]:
        check(c,h)

