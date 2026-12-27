# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Checks R100-X independently of search.py."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm, isqrt
from collections import Counter


def up(F):
    for i in range(isqrt(F),F+1):
        if not (i*i)%F:
            return i
    raise ValueError(F)


def integer_checks():
    cnt = Counter()
    for K,M,N in combinations(range(1,56),3):
        t=gcd(K,M,N)
        u,v,w=[gcd(x,y)//t for x,y in ((K,M),(K,N),(M,N))]
        a,b,c=K//(t*u*v),M//(t*u*w),N//(t*v*w)
        L=lcm(K,M,N)
        C=(w*b*c)**2+(v*a*c)**2+(u*a*b)**2
        assert L==t*u*v*w*a*b*c
        B=sum(Fraction(1,x*x) for x in (K,M,N)).denominator
        Fu,Fv,Fw=[gcd(j*j,C) for j in (u,v,w)]
        F0=gcd(L*L,C)//(Fu*Fv*Fw)
        assert L*L==B*Fu*Fv*Fw*F0 and t*t%F0==0
        assert t%up(F0)==0
        cnt['triple']+=1
        cnt['common and pair']+=F0>1 and max(Fu,Fv,Fw)>1
        cnt['two simultaneous nontrivial']+=sum(F>1 for F in (Fu,Fv,Fw))>=2
        for x,y,z,s,r,q,F,G,H in ((u,v,w,c,b,a,Fu,Fv,Fw),(v,w,u,b,a,c,Fv,Fw,Fu),(w,u,v,a,c,b,Fw,Fu,Fv)):
            assert gcd(x,s)==1 and gcd(G,H)==1
            assert ((z*r)**2+(y*q)**2)%F==0
            U=x//up(F)
            assert U*up(F)==x
            assert gcd(U*up(F)*s*z*q,G)==gcd(U*up(F)*s*y*r,H)==1
            for mod,coef,D in ((G,z,q),(H,y,r)):
                if mod>1:
                    left=U*pow(s,-1,mod)%mod
                    right=coef*pow(up(F)*D,-1,mod)%mod
                    assert (left**2+right**2)%mod==0
                    cnt['modular relation']+=1
    assert min(cnt.values())>0
    print(dict(cnt))


def certificates():
    rows = [
        (0,0,[15,10,0,0,18,18,0,18,18,9,0,9],[54,-47,18]),
        (0,1,[9,8,0,0,12,0,6,12,6,3,6,3],[36,-31,0]),
        (1,0,[30,23,0,0,36,0,18,18,36,9,9,18],[108,-91,0]),
        (1,1,[42,40,18,27,45,0,36,36,36,18,18,18],[135,-116,0]),
    ]
    basis = [tuple(int(i==j) for i in range(13)) for j in range(13)]
    for V,W,weights,rhs in rows:
        assert min(weights)>=0 and -rhs[1]*54<=rhs[0]*47
        for u,v,w,a,b,c,t,gu,gv,gw,A,T,Z in basis:
            k,m,n=t+u+v+a,t+u+w+b,t+v+w+c
            l=t+u+v+w+a+b+c
            beta=l-A-gu-gv-gw
            vec=[3*k-2*m,3*m-2*n,A-t,beta-T,3*Z-3*T-2*k+beta,gu-u,
                 T-m-v-a+2*gu,T-n+gv+V*(gv-u-a),T-n+gw+W*(gw-u-b),
                 T-l+A+u+c,T-l+A+v+b,T-l+A+w+a]
            assert sum(x*y for x,y in zip(weights,vec))==sum(x*y for x,y in zip(rhs,(Z,n,a)))
    print("certificates",len(rows),"coordinates",len(basis))


def family():
    X=4**9
    count=0
    samples=lambda A,B:[A,(A+B)//2,B]
    K,M,N=4**4,4**6,X
    for k,m,n in product(samples((K+9)//10,K//5),samples((M+4)//5,3*M//10),samples((3*N+4)//5,9*N//10)):
        R=sum(Fraction(1,u*u) for u in (k,m,n))
        assert R.denominator<=(k*m*n)**2
        for x in (k,m,n):
            assert Fraction(1,x*x)<=R<Fraction(1,(x-1)**2)
            R-=Fraction(1,x*x)
        assert not R
        count+=1
    print("ordinary examples",count)


if __name__=='__main__':
    certificates()
    integer_checks()
    family()
