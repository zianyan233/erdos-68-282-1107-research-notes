# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Alternative integer valuation test: prime support comes from the four chosen roots."""
from math import gcd,prod
from fractions import Fraction as Q
from collections import Counter
from pathlib import Path
from contextlib import redirect_stdout
import io,runpy
if not __debug__:raise RuntimeError()
def fac(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while not n%p:n//=p
        p+=1
    if n>1:yield n
def order(n,p):
    assert n>0
    i=0
    while n%p==0:i+=1;n//=p
    return i
stats=Counter()
def check(n,m,N,h):
    if h>=n:return
    L=(n*m*N)**2
    v=sum(L//(x*x) for x in (n,m,N))
    if (h-1)**2*(L+h*h*v)>=L*h*h:return
    q=L//gcd(v,L)
    q0=L*h*h//gcd(v*h*h+L,L*h*h)
    support=set().union(*(fac(j) for j in (n,m,N,h)))
    b,b0=[prod(p**(order(k,p)//2) for p in support) for k in (q,q0)]
    w=q//gcd(q,n*m);s=n*m//gcd(n*m,N);r=N//gcd(n*m,N)
    u=w//(r*r);B=w//r;t=b//B
    X,rem=divmod(w*w*n*(v*((n*r)**2+s*s)-L*r*r),L*r*r)
    assert not rem and X>0
    E=X*X+(w*w*s//r)**2
    F,rem=divmod(u*((n*r)**2+s*s),m)
    assert not rem and E%F==0
    Y=E//F;G=gcd(X,Y);x=X//G;y=Y//G
    C=u*G*G//s;A=h//gcd(h,b);D=b//gcd(h,b)
    J,rem=divmod(C*t*t*(w*w*x*x+y*y),G)
    assert not rem and J>0
    Z=D**2*u**2*x**2*C**4*t**8*y**8+A**2*C**2*y**2*t**2*J**4
    assert b0%(A*D)==0 and (b0*Z)%r==0
    for p in support:
        delta=order(r,p)-order(b0,p)
        if delta<=0:continue
        assert order(h,p)==order(N,p)
        assert order((N//gcd(N,h))**2+(h//gcd(N,h))**2,p)>=2*delta-1
        assert order(Z,p)>=delta
        stats['retained primes']+=1
    stats['quadruples']+=1
    if Z%r:stats['untrimmed failure']+=1
    if C>1 and J%C:stats['J not multiple C']+=1
enum=runpy.run_path(str(Path(__file__).resolve().parents[2]/'round57/r57-X/rebuild.py'))['enum']
with redirect_stdout(io.StringIO()):
    triples=[r[:3] for w in range(1,5) for r in enum(w)]
for n,m,N in triples+[(29,10513,1524385)]:
    if N>10**10:continue
    for h in (1,2,5,13,17,41):
        check(n,m,N,h)
for n in (12,17,25,36):
    for m in (111,175,213):
        for N in (5*n*m,10*n*m,13*n*m,25*n*m,4*n*m//3):
            if (n-1)**2*sum(Q(1,j*j) for j in (n,m,N))>=1 or (m-1)**2*(Q(1,m*m)+Q(1,N*N))>=1:continue
            for h in range(1,10):check(n,m,N,h)
print(stats)
