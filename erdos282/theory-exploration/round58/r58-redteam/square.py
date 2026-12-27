# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Direct rational reconstruction with square part obtained by trial division of each denominator."""
from fractions import Fraction as F
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
def part(q):
    b=1;p=2
    while p*p<=q:
        while q%(p*p)==0:
            b*=p;q//=p*p
        p+=1
    return b
def rad(r):
    z=1;p=2
    while p*p<=r:
        if r%p==0:
            z*=p
            while r%p==0:r//=p
        p+=1
    return z*r
def check(n,m,N):
    v=F(1,n*n)+F(1,m*m)+F(1,N*N)
    if not (5<=n<m<N and (n-1)**2*v<1 and (m-1)**2*(v-F(1,n*n))<1):return
    z=F(n*m,N);r,s=z.denominator,z.numerator
    a,q=v.numerator,v.denominator
    w=q//gcd(q,n*m);B=w//r;u=B//r
    b=part(q);t=b//B
    assert u*r*r==w and t*B==b and gcd(t,r)==1
    X=w*w*n*(v*(n*n+z*z)-1)
    assert X.denominator==1
    X=int(X)
    f=w*(n*n+z*z)/m
    assert f.denominator==1
    Y=(X*X+w**4*z*z)/f
    assert Y.denominator==1
    G=gcd(X,int(Y));x=X//G;y=int(Y)//G
    C=u*G*G//s
    assert C*s==u*G*G
    L=w*n*m//q
    assert w*w*f+Y==X*L*a and C*t*t*L%G==0
    j,rem=divmod(C**3*t*t*(w*w*x*x+y*y),G)
    assert not rem and j>0
    assert gcd(F(N,b).denominator,r)==1
    diff=F(N,b)-F(u*G*G*x,C*y*t)
    assert diff.numerator%(r*r)==0
    assert n<=F(2*X*x*x,y*y)+F(2*B**12*X**5,x**6*y*y*C**4)+F(B*B*u*u*X**3,x**4*C*C)
    stats['triples']+=1
    if r>1:stats['new prime support or order']+=1
    if b>=n:return
    start=v+F(1,b*b)
    if part(start.denominator)>1:return
    assert (F(N,b)**2+1).numerator%(r*r//rad(r))==0
    assert (u*u*G**4*x*x+(C*y*t)**2)%r==0
    assert (u*u*x*x*C**12*t**8*y**8+(C*y*t)**2*j**4)%r==0
    stats['squarefree with predecessor']+=1
    if r>1 and start*(b-1)**2<1:
        stats['ordinary predecessor with r>1']+=1
        winners.add((b,n,m,N,r,str(start)))
stats=Counter();winners=set()
for n in range(5,28):
    for m in range(n+1,72):
        for N in [m+3,m**2,n*m+1,2*n*m,5*n*m,7*n*m,13*n*m,25*n*m,34*n*m]:
            check(n,m,N)
        for r in (1,2,5,13):
            for s in (1,2,3,4,5,6):
                if n*m*r%s==0:check(n,m,n*m*r//s)
for triple in ((5,101,1010),(29,673,39034),(4229,1100581,9308714098),(29,10513,1524385)):
    check(*triple)
assert (5,29,10513,1524385,5,'62788/1524385') in winners
print(stats,sorted(winners)[:8])
