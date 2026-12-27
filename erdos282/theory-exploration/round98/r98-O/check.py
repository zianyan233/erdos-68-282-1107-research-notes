# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent rational and local tests for R98-O. No asymptotic oracle."""
from fractions import Fraction as F
from math import gcd
from itertools import product

def center(lab,fees):
    # The zero is a normalized Q-limit; never divide by it.
    s=-F(fees[0]*lab[1],2)
    for x,y,g in zip(lab,lab[1:-1],fees):
        s=s*(s+g*y)/(g*x)
    return s+fees[-1]*lab[-1]

def derivative_test():
    n=0
    for X,A,B,E in product([11,23,41], [4,8,16,32],[4,8,16,32],
                           [4,8,16,32,'2X','4X','8X']):
        if isinstance(E,str):E=int(E[:-1])*X
        for g,h,t,v in product([1,3,5,7],repeat=4):
            t1=center([A,X,0,X],[g,h,t])
            t2=center([X,B,0,E],[g,h,t])
            t3=center([A,X,B,0,E],[g,h,t,v])
            assert 16*h*A*A*t1==X*(g*g*X*X+16*h*t*A*A)
            assert 16*h*X*X*t2==g*g*B**3+16*h*t*X*X*E
            assert 256*h*h*t*A**4*B*t3==g*g*X*X*(g*X*X-4*h*A*B)**2+256*h*h*t*v*A**4*B*E
            assert min(t1,t2,t3)>0
            n+=1
    print('direct rational center demands',3*n)

def trim(p):
    while p and not p[-1]:p.pop()
    return p
def gcddegree(p):
    p=list(map(F,p))
    r=[i*p[i] for i in range(1,len(p))]
    while r:
        while len(p)>=len(r):
            j=len(p)-len(r)
            s=p[-1]/r[-1]
            for i,c in enumerate(r):p[i+j]-=s*c
            trim(p)
        p,r=r,p
    return len(p)-1

def squarefree():
    n=0
    # No a priori factor formula: Euclidean gcd in Q[T] against derivative.
    for A,B,g,h,t,v in product([4,8,16,32],[4,8,16,32],[1,3,5,7],[1,3,5,7],[1,3],[1,3]):
        if g*h*B>=4*A:continue
        c=4*h*A*B
        k=256*h*h*t*v*A**4*B
        for E in [4,8,16,32]:
            assert gcddegree([k*E,0,g*g*c*c,0,-2*g**3*c,0,g**4])==0
            n+=1
        for e in [2,4,8,16,32]:
            assert gcddegree([k*e,g*g*c*c,0,-2*g**3*c,0,g**4])==0
            n+=1
    print('type III exact gcds',n)

def lift(root,poly,p,a):
    M=p
    assert poly(root)%p==0
    for _ in range(1,a):
        cand=[root+j*M for j in range(p) if poly(root+j*M)%(M*p)==0]
        assert len(cand)==1
        root=cand[0]; M*=p
    return root

def synthetic():
    # Normalized type II with E=2X: X,1,Q,2X,Q,1; fees 1,1,1,3,1.
    # These are q-adic data, without a size/primality assertion on X.
    # beta^3=-1/32; the next output is 1/2-12*beta*u.
    n=0
    for q,b0,t0 in [(11,1,4),(23,19,1),(47,30,14),(59,20,23)]:
        for a in [1,2,3,5,8,13]:
            Q=q**a
            beta=lift(b0,lambda b:32*b**3+1,q,2*a)
            t=lift(t0,lambda t:t*t+6*beta,q,a)
            u=(1-2*t)*pow(24*beta,-1,Q)%Q
            X=(beta+Q*u)%(Q*Q)
            for offset in (0,1,2,3):
                z=-pow(2,-1,Q*Q)+offset*Q
                z=z*(z+1)*pow(X,-1,Q*Q)%(Q*Q)
                z=z*(z+Q)%(Q*Q)
                assert (z+2*X)%Q==0
                z=z*(z+2*X)//Q%Q
                assert z==t
                z=z*(z+3*Q)*pow(6*X,-1,Q)%Q
                assert (z+1)%Q==0
                n+=1
    print('two-contact synthetic lifts',n)

def ordinary():
    b=3396709
    h=[29]
    den=[b]
    for _ in range(7):
        x=h[-1]
        n=-(-b//x)
        n+=1-n%2
        r=n*x-b
        g=gcd(r,b*n)
        assert g==1 and 0<r<2*x
        b*=n
        den.append(b)
        h.append(r)
    assert h==[29,32,19,16,29,16,19,32]
    assert (2*den[0]+32)%19==0 and (2*den[0]+32)%(19**2)!=0
    X,D,Q=29,16,19
    beta=lift(X*pow(D,-1,Q)%Q,lambda b:2*b*b+1,Q,2)
    u=(X-beta*D)//Q%Q
    F0=lambda u:(pow(beta,-3,Q)*u+pow(2*beta,-1,Q))%Q
    assert F0(u)==den[3]*pow(D,-1,Q)%Q
    def G(u):
        v=F0(u)
        v=v*(v+beta)%Q
        v=v*(v+1)*pow(beta,-1,Q)%Q
        return (v*v+2)%Q
    roots=[s for s in range(Q) if G(s)==0]
    assert u in roots and len(roots)<=8
    print('ordinary',den[0],h,'beta mod 361',beta,'u',u,'G roots mod 19',roots)

if __name__=='__main__':
    derivative_test()
    squarefree()
    synthetic()
    ordinary()

