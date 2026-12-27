# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent audit using integer cells and rational-root divisibility."""
from itertools import product
from fractions import Fraction as F
from math import gcd,lcm,isqrt
from functools import lru_cache
def cells():
    # Work in integers scaled by 6. Every possible transition threshold is
    # integral. Include each order, even for two heads in the same cell.
    menu=set()
    for a,b in product(range(6,12),range(6,24)):
        if b<a:continue
        for s in [-1,1]:
            x,z=(a,b) if s==1 else (b,a)
            for M in [1,3]:
                if M==3 and 3*b>=4*(a+1):continue
                def tr(i,j):
                    good=[]
                    for T in [1,2,4]:
                        for f,g in product([1,3],repeat=2):
                            if f*g%8!=M:continue
                            if 6*f*T < 2*(i+1) and g*j < 12*T:good.append((T,f,g))
                    return good
                A=tr(z,x);B=tr(x,z)
                if not A or not B:continue
                for (T,g,h),(E,t,v) in product(A,B):
                    before=(s,M,T,g,h,E,t,v)
                    if s==1 and (3*b<4*(a+1) or b+1>3*a):
                        menu.add(before+(0,0,0,0,0))
                    for (U,k,n),(J,m,_) in product(A,B):menu.add(before+(U,k,n,J,m))
    return menu
def compose(T,g,h,E,t,v,U,k,n,J,m):
    # Clear denominators of the condition polynomial in gamma, low to high.
    alpha=F(g*g*T**3,16*h*t*E)
    K=[-F(g*T,4),F(2*t*E)]
    def mul(p,q):
        r=[F(0)]*(len(p)+len(q)-1)
        for i,a in enumerate(p):
            for j,b in enumerate(q):r[i+j]+=a*b
        return r
    def add(p,a):return [p[0]+a]+p[1:]
    y=[-a/(v*alpha) for a in mul(K,add([E*b for b in K],v*alpha))]
    if U:
        z=mul(y,add(y,k*U))
        C=add(mul(z,z),-alpha*k*k*n*m*U*J)
    else:
        C=add(mul(y,y),-3*alpha)
    while not C[0]:C=C[1:]
    D=lcm(*(v.denominator for v in C))
    z=[int(D*v) for v in C]
    c=gcd(*z)
    return tuple(a//c for a in z)

@lru_cache(maxsize=None)
def divisors(v):
    small=[]
    while v%2==0:v//=2;small.append(2)
    while v%3==0:v//=3;small.append(3)
    D=set()
    for k in range(1,isqrt(v)+1):
        if v%k==0:D|={k,v//k}
    for p in small:D|={p*x for x in D}
    return sorted(D)

def audit():
    menu=cells()
    pol={t:compose(*t[2:]) for t in menu}
    found=set()
    for t,P in pol.items():
        for a,b in product(divisors(abs(P[0])),divisors(abs(P[-1]))):
            if gcd(a,b)>1:continue
            v=P[-1];r=1
            for c in P[-2::-1]:
                r*=b
                v=v*a+r*c
            if v==0:found.add(t+(F(a,b),))
    from menu import expected
    assert found==expected
    print('integer subcells',len(menu),'configurations;',len(set(pol.values())),
          'primitive polynomials;',len(found),'positive-root configurations')

def tangent():
    # Forward p^2 center images, reducing only after division by p.
    def red(r,M):
        return r.numerator*pow(r.denominator,-1,M)%M
    def lifts(alpha,p):
        for s in range(1,p):
            if (s*s+red(alpha,p))%p==0:
                yield next(t for t in range(s,p*p,p) if (t*t+red(alpha,p*p))%(p*p)==0)
    def step(a,g,x,y,M):return a*(a+g*y)*pow(g*x,-1,M)%M
    count=[0,0]
    for p in [17,19,23,29,31,37,41,43,47]:
        M=p*p
        for gamma in [F(1,2),F(7,3), F(5)]:
            for A,h,(g,l) in product((1,2,4),(1,3),((1,3),(3,1))):
                alpha=F(48*A*A,h*h)
                for s in lifts(alpha,p):
                    z=(s+red(gamma,M)*p)%M
                    a=red(-F(h*z,2),M)
                    b=step(a,h,A,z,M)
                    c=step(b,g,z,2*p,M)
                    assert (c+l*z)%p==0
                    y=c*((c+l*z)//p)*pow(2*l,-1,p)%p
                    assert y==red(l*gamma*s-F(12*A,h),p)
                    count[0]+=1
            for B,E,g,h,t,v in product((1,2,4),(1,2,4),(1,3),(1,3),(1,3),(1,3)):
                alpha=F(g*g*B**3,16*h*t*E)
                for s in lifts(alpha,p):
                    z=(s+red(gamma,M)*p)%M
                    a=red(-F(g*B,2),M)
                    b=step(a,g,z,B,M)
                    c=step(b,h,B,p,M)
                    assert (c+t*E)%p==0
                    d=c*((c+t*E)//p)*pow(t,-1,p)%p
                    y=step(d,v,E,z,p)
                    K=2*t*E*gamma-F(g*B,4)
                    assert y==red(-K*(E*K+v*alpha)/(v*alpha),p)
                    count[1]+=1
    print('independent forward tangent comparisons I,II',count)

if __name__=='__main__':
    audit()
    tangent()

