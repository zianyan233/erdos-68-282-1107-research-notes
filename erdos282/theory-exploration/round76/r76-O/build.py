# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd,isqrt,prod
if not __debug__:raise RuntimeError
def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))
def root(x,p):
    x%=p
    if not x:return 0
    if pow(x,(p-1)//2,p)!=1:return None
    e=p-1;s=0
    while e%2==0:e//=2;s+=1
    v=2
    while pow(v,(p-1)//2,p)==1:v+=1
    w=pow(v,e,p);r=pow(x,(e+1)//2,p);t=pow(x,e,p)
    while t!=1:
        i=1
        while pow(t,2**i,p)!=1:i+=1
        z=pow(w,2**(s-i-1),p)
        r=r*z%p;w=z*z%p;t=t*w%p;s=i
    assert r*r%p==x
    return r
def crt(cs):
    m=prod(p for p,_ in cs)
    return sum(t*(m//p)*pow(m//p,-1,p) for p,t in cs)%m,m
for a in range(160000001,163000000,6):
    A=8*a;X=A-1;B=A-63;C=B+3;D=C+3;c=C//4
    if B%3!=1 or gcd(D,7*19*41)>1:continue
    if not all(prime(x) for x in (a,c,B)):continue
    l=root(B,a);p=root(-pow(21,-1,B),B)
    if l is None or p is None:continue
    def L(t,m):
        delta=root(A*A+4*X*(A*t-B),m)
        if delta is None:return None
        return (A+delta)*pow(2*X,-1,m)%m
    j=L(pow(5,-1,c),c)
    if j is None:continue
    w=next((v for v in (L(p,B),L(-p,B)) if v is not None),None)
    if w is None:continue
    z=next(z for z in range(1,32,2) if (X*z*z-A*z+B-A)%32==0)
    cs=[(a,l),(c,j),(B,w),(32,z),(3,2),(D,1)]
    t,m=crt(cs)
    print('A B C D',A,B,C,D,'CRT',cs,'base period',t,m)
    for k in range(3):
        b=X*(t+k*m)-A;choices=[]
        for i,y in [(X,A),(A,B),(B,C),(C,D)]:
            n=(b//i+1)|1
            assert i*n-b==y and gcd(b*n,y)==1
            choices.append(n);b*=n
        L0,P,x,d=choices;Q=x//3
        assert P%3==Q%3==2 and x%3==0 and (5*P-1)%C==0
        assert (x+1)%C==0 and gcd(P,Q)==1
    break
else:raise AssertionError('no example')
