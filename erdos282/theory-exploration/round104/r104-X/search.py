# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Algebra for finding a rational orbit on quadratic units.
All polynomials use descending coefficients, integral arithmetic.
"""
from functools import lru_cache
from math import gcd, isqrt
import sys
from collections import Counter
import itertools

def strip(a):
    for i,x in enumerate(a):
        if x:return tuple(a[i:])
    return ()

def add(a,b):
    if len(a)<len(b):a,b=b,a
    if not b:return a
    return strip(a[:-len(b)]+tuple(x+y for x,y in zip(a[-len(b):],b)))

def mul(a,b):
    if not a or not b:return ()
    ans=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:ans[i+j]+=x*y
    return tuple(ans)

def neg(a):return tuple(-x for x in a)
def scale(a,k):return tuple(k*x for x in a) if k else ()
def sub(a,b):return add(a,neg(b))

one=(1,)
var=(1,0)

def qr(a,b):
    assert b and b[0]==1
    a=list(a)
    N=len(a)+1-len(b)
    if N<=0:return (),tuple(a)
    for i in range(N):
        x=a[i]
        if x:
            for j in range(1,len(b)):a[i+j]-=x*b[j]
    return tuple(a[:N]),strip(a[N:])

def quo(a,b):
    q,r=qr(a,b)
    assert not r
    return q

@lru_cache(None)
def T(n):
    if n==0:return (2,)
    if n==1:return var
    return sub(T(n-1)+(0,),T(n-2))

def comp(a,p):
    f=()
    for x in a:
        f=add(mul(f,p),(x,) if x else ())
    return f

@lru_cache(None)
def cyclo(n):
    p=(1,)+(0,)*(n-1)+(-1,)
    for k in range(1,n//2+1):
        if n%k==0:p=quo(p,cyclo(k))
    return p

@lru_cache(None)
def psi(n):
    if n==1:return (1,-2)
    if n==2:return (1,2)
    p=cyclo(n)
    k=len(p)//2
    assert p==p[::-1] and len(p)==2*k+1
    f=(p[k],) if p[k] else ()
    for j in range(1,k+1):
        if p[k-j]:f=add(f,scale(T(j),p[k-j]))
    return f

@lru_cache(None)
def power(n,e):
    if e==1:return psi(n)
    if e==0:return one
    return mul(psi(n),power(n,e-1))

def deg(n):
    return len(psi(n))-1

def weight(b):
    return sum(deg(n)*e for n,e in b)

def poly(b):
    f=one
    for n,e in b:f=mul(f,power(n,e))
    return f

@lru_cache(None)
def pull(n,d):
    return tuple((n*k,2 if n<=2<n*k else 1) for k in range(1,d+1) if d%k==0 and gcd(n*k,d)==k)

def pulls(b,d):
    return tuple(sorted((k,e*j) for n,e in b for k,j in pull(n,d)))

def maxunion(b,c):
    d=dict(b)
    for k,e in c:d[k]=max(e,d.get(k,0))
    return tuple(sorted(d.items()))

def complement(a,b):
    bb=dict(b)
    return tuple((k,e-bb.get(k,0)) for k,e in a if e>bb.get(k,0))

def divisors(factors,lo,hi):
    N=len(factors)
    rem=[0]*(N+1)
    for i in range(N-1,-1,-1):
        n,e=factors[i]
        rem[i]=rem[i+1]+e*deg(n)
    def rec(i,tup,d):
        if i==N:
            yield tup,d
            return
        n,e=factors[i]
        st=1 if n<=2 else 2
        a=deg(n)
        for j in range(0,min(e,(hi-d)//a)+1,st):
            if rem[i+1]+d+j*a<lo:continue
            yield from rec(i+1,tup+(((n,j),) if j else ()),d+j*a)
    if lo<=hi and lo<=rem[0]:yield from rec(0,(),0)

def bases(hmax,nmax):
    f=[]
    for n in range(1,nmax+1):
        e=hmax//deg(n)
        if n>2:e-=e%2
        if e:f.append((n,e))
    yield from divisors(tuple(f),1,hmax)

