# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Forward exact checks of the small-parameter identities and inverse enumeration."""
from fractions import Fraction as F
from math import gcd
from collections import Counter
if not __debug__:raise RuntimeError()
def part(a):
    q=a.denominator;p=2;b=1
    while p*p<=q:
        while q%(p*p)==0:q//=p*p;b*=p
        p+=1
    return b
def exact(x):
    assert x.denominator==1 and x>0
    return x.numerator
def triple(n,m,N):
    z=F(n*m,N);s,r=z.numerator,z.denominator
    v=sum(F(1,i*i) for i in (n,m,N));b=part(v)
    w=v.denominator//gcd(v.denominator,n*m)
    X=exact(w*w*n*(v*(n*n+z*z)-1))
    Y=exact((X*X+w**4*z*z)*m/(w*(n*n+z*z)))
    assert Y<100*w**3
    G=gcd(X,Y)
    x=X//G;y=Y//G
    u=exact(F(w,r*r));B=r*u;t=exact(F(b,B));C=exact(F(u*G*G,s))
    assert w*B**3*G%C==0
    j=exact(F(C*t*t*(w*w*x*x+y*y),G))
    W=F(7*w*w,X);D=t**32*u**10*W**5*x**6*y*y*C**4
    assert W>=1 and j<300*C*t*t*W**3*x**3
    assert n<=10**5*(b**16+b**32/D)
    # recover the triple from small data and r, without the input fraction
    H=exact(F(C*t*t*((r*r*u*x)**2+y*y),j))
    zz=F(u*H*H,C*r)
    f=F((H*x)**2+w**4*zz*zz,H*y)
    n1=exact((f*f+(w*zz)**2)/(H*x));m1=exact(w*(n1*n1+zz*zz)/f)
    assert (n1,m1,exact(n1*m1/zz))==(n,m,N)
    return v,b,r,u,x,y,C,t,j,D
def run(n,m,N):
    if m<=n or N<=m:return
    z=F(1,m*m)+F(1,N*N)
    if (n-1)**2*(z+F(1,n*n))>=1 or (m-1)**2*z>=1:return
    v,b,r,u,x,y,C,t,j,D=triple(n,m,N)
    c['triples']+=1
    if C>1:c['C>1']+=1
    for h in range(1,min(n,15)):
        a=v+F(1,h*h)
        if (h-1)**2*a>=1:continue
        b0=part(a)
        alpha=F(h,b).numerator;beta=F(h,b).denominator
        assert b0%(alpha*beta)==0
        R=r//gcd(r,b0)
        M=beta**2*u**2*x**2*C**4*t**8*y**8+alpha**2*C**2*y**2*t**2*j**4
        assert M%R==0
        assert b<=10**6*b0**3*D**4
        c['prefix']+=1
        if R>1:
            c['nontrivial']+=1
            c['alpha>1']+=int(alpha>1);c['beta>1']+=int(beta>1)
            if M%r:c['trimming necessary']+=1
c=Counter()
for n in range(5,29):
    for m in range(n+1,90,4):
        for N in [2*m+1,n*m+3,2*n*m,5*n*m,25*n*m,10*n*m,13*n*m,4*n*m//3,n*m//2,9*n*m//2]:
            run(n,m,N)
for v in ((5,101,1010),(29,10513,1524385),(58,338,4901),(13,34,442),(41,674,13817)):
    run(*v)
print(c)
