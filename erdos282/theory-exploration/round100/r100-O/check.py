# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R100 finite certificates and independent row replays."""
from collections import Counter
from itertools import product
from math import gcd

def quintics():
    blocked=Counter()
    tested=0
    for C,B,f,k,n,t in product([1,2,4],[1,2],[1,3],[1,3],[1,3],[1,3]):
        N=512*k*k*n*t*C**4*B
        p=next(p for p in [5,7,11,13,29] if
               all((f*f*r*(f*r*r-4*k*C*B)**2-N)%p for r in range(p)))
        blocked[p]+=1
        # All possible prime factors of a numerator are 2 and 3.
        for i,j,v in product(range(18),range(5),[1,3,9,27,81]):
            u=(2**i)*(3**j)
            if N%u or f**4%v or gcd(u,v)>1:continue
            assert f*f*u*(f*u*u-4*k*C*B*v*v)**2!=N*v**5
            tested+=1
    assert list(blocked[p] for p in [5,7,11,13,29])==[24,31,20,18,3]
    print('prime witnesses',dict(sorted(blocked.items())),'direct rational checks',tested)

def entrance():
    count=0
    for p,e,A,f,(g,h),choice in product([7,13,19,31],[1,2,4],[8,16],[1,3],[(1,3),(3,1)],[0,1]):
        V=p**e;M=V*V
        target=(choice*48*A*V*pow(f*h,-1,M)-48*A*A*pow(f*f,-1,M))%M
        for root in range(p):
            if (root*root-target)%p:continue
            U=root
            for j in range(1,2*e):
                U=next(U+t*p**j for t in range(p) if ((U+t*p**j)**2-target)%(p**(j+1))==0)
            for delta in [0,1,2]:
                s=(-f*U*pow(2,-1,M)+delta*V)%M
                w=s*(s+f*U)*pow(f*A,-1,M)%M
                c=w*(w+2*g*V)*pow(g*U,-1,M)%M
                assert (c+h*U)%V==0
                y=c*((c+h*U)//V)*pow(2*h,-1,V)%V
                out=y*(y+2*g*V)*pow(g*U,-1,V)%V
                assert (out+h*U)%V==0
                assert (f*y-(2*choice-1)*12*A)%V==0
                count+=1
    print('successive prime-power entrance hits',count)

def ord2(n):
    assert n
    return (n&-n).bit_length()-1
def dyadic():
    count=0
    for g,h,M,r0 in [(1,3,3,-3),(3,1,9,-1)]:
        for r in range(1,65536,2):
            assert ord2(g*g*r*(g*r*r-h)**2+4*h*h*M)==2+ord2(r-r0)
            count+=1
    print('dyadic Taylor checks',count)
def ordinary():
    for U,b,V,B,fees,r0 in [(113,16194603,109,64,[1,3,3,1],-3),
                            (61,591891,19,32,[3,1,3,3],-1)]:
        x=U
        h=[x];g=[]
        start=b
        for _ in range(4):
            a=-(-b//x);a+=1-a%2
            r=a*x-b
            fee=gcd(r,a*b)
            x=r//fee
            b=a*b//fee
            h.append(x);g.append(fee)
        assert h==[U,2*V,U,B,V] and g==fees
        W=ord2(2*start+2*g[0]*V)
        m=V.bit_length()-1
        assert 2*W>=m and ord2(V-r0*U)>=m-2
        print('ordinary',start,h,g,'W2',W,'slope numerator',V-r0*U)
if __name__=='__main__':
    quintics()
    entrance()
    dyadic()
    ordinary()

