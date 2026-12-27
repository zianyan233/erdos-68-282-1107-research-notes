# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Factor reconstruction without an l,g cutoff. Then reverse-map actual general triples."""
from math import isqrt,gcd
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
def divs(n):
    r=[1];p=2
    while p*p<=n:
        if n%p==0:
            d=r[:]
            while n%p==0:
                n//=p
                d=[p*x for x in d];r+=d
        p+=1
    return r if n==1 else r+[n*i for i in r]
def allunit():
    for J in range(1,7):
        for s in divs(J**10):
            E=J**2+s*s
            for L in divs(E):
                if E%(L**2):continue
                for h in divs(E//(L*L)):
                    g=E//(h*L*L)
                    n,v=divmod(h*h*L*L+s*s,J)
                    B,t=divmod(h**3*L**2+(2*h+g)*s*s,J*J)
                    if v or t or n<5:continue
                    m=B*L
                    N,t=divmod(n*m,s)
                    if t or N<=m or m<=n:continue
                    num=n*n+m*m+s*s;den=n*n*m*m
                    q=den//gcd(num,den)
                    if q//gcd(q,n)!=B or n*m%q or (n-1)**2*num>=den or s*s*(m-1)**2>=(2*m-1)*n*n:continue
                    yield (num*q//den,q,n,m,N)
rows=list(allunit())
assert sorted(rows)==[(3,65,5,13,65),(3,260,10,26,130),(3,442,13,34,442),(3,9802,58,338,4901)]
print('unit',sorted(rows))
stats=Counter()
def check(n,m,N):
    W=n*m
    x=F(1,n*n)+F(1,m*m)+F(1,N*N)
    if (n-1)**2*x>=1 or (m-1)**2*(x-F(1,n*n))>=1:return
    a,q=x.numerator,x.denominator
    w=q//gcd(q,W)
    r=N//gcd(N,W);s=W//gcd(N,W)
    assert w%r==0 and q%(r*r)==0 and q%((w//r)**2)==0
    A=gcd(q,n);k=n//A;B=q//A
    h=(a*n*n-q)//A;l=w*m//B;S=w*w*s//r
    J=k*(a*h*l*l-A*w*w)
    g=J*k*a-w*w*h
    assert 0<J<7*w*w and g>0 and h*l*l*g==J*J+S*S
    assert J*w*w*n==h*h*l*l*w*w+S*S and J*J*w*w*B==h**3*l*l*w**4+(2*h*w*w+g)*S*S
    assert J**10*w**6%s==0
    if w==1:assert (a,q,n,m,N) in rows
    stats['unit' if w==1 else 'nonunit']+=1
    if gcd(w,s)>1:stats['noncoprime']+=1
    if r>1:stats['new']+=1
for n in range(5,33):
    for m in range(n+1,8*n):
        for N in (n*m,2*n*m,n*m+1,n*m//2,3*n*m//2,1+isqrt(m**4//(2*m-1))):
            check(n,m,N)
for a,q,n,m,N in rows:check(n,m,N)
check(41,2059,84419)
print(stats)
