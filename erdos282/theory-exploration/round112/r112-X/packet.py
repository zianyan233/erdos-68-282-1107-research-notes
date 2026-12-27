# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Decompose trace factors modulo hidden C frequencies; search greedy positive packets."""
from functools import lru_cache
from itertools import combinations, product
from math import gcd,isqrt
from fractions import Fraction as Q


def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                r[i+j]+=x*y
    return tuple(r)


@lru_cache(None)
def divs(n):
    return tuple(d for d in range(1,n+1) if n%d==0)


@lru_cache(None)
def trace(n):
    if n<2:return ((2,),(1,0))[n]
    a=list(trace(n-1)) + [0]
    for j,y in enumerate(trace(n-2)):
        a[j+2]-=y
    return tuple(a)


def den(n):
    a=trace(n)
    return a[:-1]+(a[-1]-2,)


def divide(a,b):
    assert b[0]==1
    q=list(a)
    for i in range(len(a)-len(b)+1):
        if q[i]:
            for j in range(1,len(b)):q[i+j]-=q[i]*b[j]
    assert not any(q[len(a)-len(b)+1:])
    return tuple(q[:len(a)-len(b)+1])


@lru_cache(None)
def primitive(n):
    a=den(n)
    for d in divs(n)[:-1]:
        a=divide(a,primitive(d))
    return a


def projection(a,M,basis):
    r=[0]*(M+1-len(a))+list(a)
    c={}
    for i in basis:
        if r[i]:
            x=c[i]=r[i]
            for j,y in enumerate(basis[i]):
                r[i+j]-=x*y
    return tuple(r),c


def lead(p):
    return next((j for j,x in enumerate(p) if x),0)


def records(M):
    ds=divs(M)
    basis={i:divide(den(M),den(i)) for i in ds}
    terms=[]
    for mask in range(1,1<<len(ds)):
        S=tuple(d for j,d in enumerate(ds) if (mask>>j)&1)
        p=(1,)
        for d in S:p=mul(p,primitive(d))
        r,c=projection(divide(den(M),p),M,basis)
        h=lead(r)
        if h:
            terms.append((len(p)-1,S,r,c,h))
    return sorted(terms)


def compatible(s,selected):
    return all(2*max(t[0],s[0])>=3*min(t[0],s[0]) for t,a in selected)


def add(p,t,a):
    return tuple(b+a*c for b,c in zip(p,t[2]))


def reduce(p):
    d=0
    for n in p:
        d=gcd(d,n)
    return tuple(x//d for x in p) if d>1 else p


def frequencies(selected):
    c={}
    for t,a in selected:
        for j,x in t[3].items():c[j]=c.get(j,0)+x*a
    return tuple((j,x) for j,x in sorted(c.items()) if x)


def packets(M):
    groups={}
    for t in records(M):
        groups.setdefault(t[-1],[]).append(t)
    def finish(selected,p):
        h=lead(p)
        if not h:
            yield selected
            return
        for t in groups.get(h,()):
            if not compatible(t,selected):continue
            y=t[2][h]
            if y*p[h]>=0:continue
            u,v=abs(p[h]),abs(y)
            d=gcd(u,v)
            u//=d
            v//=d
            next_sel=[(old,a*v) for old,a in selected]+[(t,u)]
            q=tuple(v*b+u*c for b,c in zip(p,t[2]))
            yield from finish(next_sel,q)

    for h,ts in groups.items():
        for t in ts:
            for s in ts:
                if t[0]*3>s[0]*2:continue
                if t[2][h]*s[2][h]>=0:continue
                u,v=abs(s[2][h]),abs(t[2][h])
                d=gcd(u,v)
                u//=d
                v//=d
                p=tuple(u*b+v*c for b,c in zip(t[2],s[2]))
                yield from finish([(t,u),(s,v)],p)


def short(p):
    return tuple((t[0],t[1],a) for t,a in sorted(p)),frequencies(p)


if __name__=='__main__':
    import sys
    for m in map(int,sys.argv[1:]):
        p=list(packets(m))
        print('M',m,'count',len(p))
        for z in p[:10]:print(*short(z))

