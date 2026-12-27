# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Finite exact checks; assertions must be enabled."""
from collections import Counter
from fractions import Fraction as F
from math import gcd,isqrt


def root(r):
    return 1+isqrt((r.denominator-1)//r.numerator)


def gap(n,r):
    return n*n-1/r


def raw(r,n):
    return r.numerator*n*n-r.denominator


def split(g):
    a,b,c,f=1,1,1,1
    p=2
    while p<=g:
        j=0
        while g%p==0: g//=p; j+=1
        f*=p**(j//4)
        if j%4==1:a*=p
        if j%4==2:b*=p
        if j%4==3:c*=p
        p+=1
    return a,b,c,f


def trial():
    T=Counter()
    for n in range(5,270):
        for A in range(1,6):
            for d in range(1,A*(2*n-1)):
                if gcd(d,A)>1:continue
                G=gcd(d,n**4)
                V=d//G
                if V>12:continue
                a,b,c,f=split(G)
                assert n%(a*b*c*f)==0
                e=n//(a*b*c*f)
                r=F(A,A*n*n-d)
                assert root(r)==n
                s=r-F(1,n*n)
                assert s.numerator==V
                C=s.denominator
                assert C==a*a*b*b*c*e*e*(A*a*e*e-V*c*f*f)
                assert (C+V*n*n)*G==A*n**4
                m=root(s)
                t=s-F(1,m*m)
                D=raw(s,m)
                assert t.numerator==D//gcd(D,m**4)
                assert t.numerator*gcd(m,C)**4>=D
                if isqrt(A*V*a*c)**2!=A*V*a*c:
                    T["irrational"]+=1
                    assert isqrt(A*V*G)**2!=A*V*G
                    continue
                h=F(isqrt(A*V*G),A)
                assert h*h==gap(n,r)
                Y=n*n/h-h/2
                q=2*(m-Y)
                assert gap(m,s)==q*m+(h*h-q*q)/4
                assert gap(m,s)==q*n*n/h+(h-q)**2/4
                assert Y.denominator**2<=4*A*V
                if q==0:
                    assert h.denominator==1 and h.numerator%2==0 and n*n%h==0
                    T["Dbl"]+=1
                elif q==h:
                    assert m==n*n/h and gap(m,s)==n*n
                    T["return"]+=1
                elif D>0:
                    J=V*(h*h-q*q)/4
                    K=J.denominator*(V*q).denominator
                    assert t.numerator*int(K*J)**4%D==0
                    T["fixed divisor"]+=1
    print("arithmetic",dict(T))
    assert min(T.values())>0 and len(T)==4


def departures():
    for a in (1,2,4,8,12):
        for target in (1,3,5):
            h0=(2**a)*target
            z0=h0*(h0+3)
            r=F(1,z0*z0-h0*h0)
            z,H=z0,h0
            for step in range(a):
                assert z==root(r) and gap(z,r)==H*H
                r-=F(1,z*z)
                z=z*z//H-H//2
                H//=2
            assert z==root(r) and gap(z,r)==H*H and H==target
            r-=F(1,z*z)
            m=root(r)
            if H==1:
                assert z%2==1 and m==z*z
                r-=F(1,m*m)
                y=root(r)
                D=raw(r,y)
                assert y==z**3-(z-1)//2
                assert 4*D==(z+1)*(4*z*z-3*z+1)
                assert gcd(4*z*z-3*z+1,y)<=16
            else:
                q=F(z*z,H).denominator
                v=2*q*(m-F(z*z,H)+F(H,2))
                assert 0<v<2*q
                D=raw(r,m)
                assert 4*D==4*m*v*q+(H*q)**2-v*v and D>=m*q
                assert gcd(D,m)<=(H*q)**2
                assert (r-F(1,m*m)).numerator*(H**8*q**7)>=m
    for h in (F(1),F(3,2),F(5,3)):
        for j in (301,302,304):
            n=h.numerator*j
            r=1/(n*n-h*h)
            assert root(r)==n
            s=r-F(1,n*n)
            m=root(s)
            assert m==n*n/h and gap(m,s)==n*n
            t=s-F(1,m*m)
            l=root(t)
            k=2*(l-F(m*m,n)+F(n,2))
            if k:
                assert gap(l,t)==k*n**3/h**2+(n-k)**2/4
            else:
                z=n//2
                assert l==8*z**3/h**2-z and gap(l,t)==z*z
                u=t-F(1,l*l)
                v=root(u)
                k=2*(v-F(l*l,z)+F(z,2))
                assert gap(v,u)==k*z*(8*z*z/h**2-1)**2+(z-k)**2/4
    print("departures: both polynomials and long dyadic runs OK")


def determinant(A):
    if not A:return 1
    return sum((-1)**i*a*determinant([r[:i]+r[i+1:] for r in A[1:]])
               for i,a in enumerate(A[0]) if a)


def value(p,t):
    return sum(a*t**i for i,a in enumerate(p))


def nearest2(k):
    # k * sqrt(2)
    a=isqrt(2*k*k)
    return a+(2*k*k>a*a+a)


def progression():
    # A=V=1, a=2, b=c=f=1; F0(y)=y^2(2y^2-1).
    # Search entirely by integer tests.
    for h in range(8,500000,8):
        L=4
        b=nearest2(2*h*h)
        if b%2==0 or abs(b*b-8*h**4)*1000>b:continue
        for y in range(10**8+1,10**8+4000,2):
            k=nearest2(4*h*y)
            if abs(k*k-32*h*h*y*y)*250>k:continue
            m=isqrt(4*y*y*(2*y*y-1))+1
            if all((m+j*k+j*j*b-1)**2<4*(y+h*j)**2*(2*(y+h*j)**2-1)
                   <(m+j*k+j*j*b)**2 for j in range(-L,L+1)):
                break
        else:continue
        break
    else:raise AssertionError("no progression")
    for j in range(1,L+1):
        w=y-h*j
        Q=[m-k*j+b*j*j,k-2*j*b,b]
        assert Q==[isqrt(4*w*w*(2*w*w-1))+1,nearest2(4*h*w),nearest2(2*h*h)]
        P=[2*w**4-w*w,8*w**3*h-2*w*h,12*w*w*h*h-h*h,8*w*h**3,2*h**4]
        R=determinant([P+[0],[0]+P]+[[0]*i+Q+[0]*(3-i) for i in range(4)])
        assert R%8==1
        for v in range(1,L+1):
            z=w+h*v
            assert value(P,v)==z*z*(2*z*z-1)
            assert value(Q,v)==isqrt(4*z*z*(2*z*z-1))+1
            assert R%gcd(value(P,v),value(Q,v))==0
    print("progression y,h",y,h,"all translated ceilings and odd resultants OK")


if __name__=="__main__":
    trial()
    departures()
    progression()

