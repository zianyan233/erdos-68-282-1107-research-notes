# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Finite exact audits, independent of the asymptotic arguments."""
from fractions import Fraction as F
from itertools import product
from math import factorial,gcd,isqrt,prod


def root(r):
    return isqrt((r.denominator-1)//r.numerator)+1


def decomposition(g):
    a=b=c=f=1
    p=2
    while p*p<=g:
        e=0
        while g%p==0:
            g//=p
            e+=1
        f*=p**(e//4)
        if e%4==1:a*=p
        if e%4==2:b*=p
        if e%4==3:c*=p
        p+=1
    return a*g,b,c,f


def cells():
    count=0
    for n in range(5,130):
        for A in range(1,7):
            for d in range(1,A*(2*n-1)):
                B=A*n*n-d
                if gcd(A,B)>1: continue
                x=F(A,B)
                y=x-F(1,n*n)
                assert root(x)==n and y>0
                V=y.numerator
                G=gcd(d,n**4)
                a,b,c,f=decomposition(G)
                assert a*b*b*c**3*f**4==G
                assert n%(a*b*c*f)==0
                e=n//(a*b*c*f)
                assert V*b*c*c*f**3<2*A*e
                def den(a,e):
                    return A*a*a*b*b*c*c*f*f*e*e-V*a*b*b*c**3*f**4
                assert den(a,e)==B and den(a,0)<0
                assert den(F(V*c*f*f,2*A*e*e),e)<0
                count+=1
    print("exact cell reconstruction and sign tests",count)


def difference():
    count=0
    for d in range(1,6):
        nu=[p for p in product(range(d+1),repeat=3) if sum(p)<=d]
        coeff={p:(1+3*i)*(-1)**i for i,p in enumerate(nu)}
        def evaluate(x):
            return sum(c*prod(t**k for t,k in zip(x,a)) for a,c in coeff.items())
        for v in nu:
            if sum(v)!=d: continue
            for r in range(3):
                if v[r]==0: continue
                seq=[(j,j+2) for j in range(3) for k in range(v[j]-(j==r))]
                def diff(x,q=len(seq)):
                    if q==0:return evaluate(x)
                    j,h=seq[q-1]
                    z=list(x)
                    z[j]+=h
                    return diff(z,q-1)-diff(x,q-1)
                expected=coeff[v]*prod(factorial(i) for i in v)*prod(h for j,h in seq)
                x=[2,7,11]
                y=x[:]
                y[r]+=1
                assert diff(y)-diff(x)==expected
                count+=1
    print("top monomial recoveries",count)


def expansion():
    # Weight(u,v)=(1,2).  X^2=P^2+Puv for P=(u^2+v)^2.
    # The positive weight-2 correction is -u^2 v^2/(8P), not a polynomial.
    for a,b in ((1,1),(2,3),(4,7)):
        for t in (50,200,1000):
            u,v=a*t,b*t*t
            P=(u*u+v)**2
            X2=P*P+P*u*v
            floorX=F(isqrt(X2*10**12),10**6)
            cubic=F(P)+F(u*v,2)
            corr=F(u*u*v*v,8*P)
            assert (cubic-floorX)>0
            assert 0<=floorX-(cubic-corr)<=F((u*v)**3,16*P*P)
            assert corr==F(a*a*b*b*t*t,8*(a*a+b)**2)
    print("weighted nonpolynomial correction OK")


def transfer():
    # X(t)=t^(3/2).  Exact tests of the mark, translated lift,
    # offset interval, and the next inverse-square-root phase.
    L=100
    for j0 in range(1,10000):
        t=(10**8)**2+77831119*10**7+j0
        m=isqrt(t**3)+1
        if not (4*m-3)**2<16*t**3<(4*m-1)**2:continue
        for h in range(1,300):
            # 1/L < p-(3/2) h sqrt(t) < 2/L.
            p=isqrt(9*h*h*t)//2+1
            if 4*(p*L-2)**2<9*h*h*t*L*L<4*(p*L-1)**2:break
        else:continue
        break
    else:raise AssertionError
    for j in range(1,6):
        w=t-j*h
        assert m-j*p==isqrt(w**3)+1
        assert 4*(p*2-1)**2<36*h*h*w<4*(p*2+1)**2
        for z in range(6):
            a=w+h*z
            P=m+p*(z-j)
            x=F(1,a**3)
            assert root(x)==P
            nxt=x-F(1,P*P)
            assert nxt>0 and 1/nxt==F(a**3*P**2,P**2-a**3)
    print("translated lift and exact next map t,h,p",t,h,p)


if __name__=="__main__":
    cells()
    difference()
    expansion()
    transfer()

