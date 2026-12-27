# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Small independent branch audit. Full local balls, not the C++ free-residue compression."""
from functools import cache
from math import gcd
from itertools import product
if not __debug__:raise RuntimeError

def part(k,p):
    n=1
    while not k%p:n*=p;k//=p
    return n

def trial(N,V,H,P):
    cap={}
    for p in P:
        m=p*p
        while m*p<=H:m*=p
        cap[p]=m
    def head(x):
        x//=part(x,2)
        for p in P:x//=part(x,p)
        return x
    legal={x for x in range(2,N+1) if head(x)==1 and part(x,2)<=2**V
           and all(part(x,p)<cap[p] for p in P)}
    opts={}
    for x in legal:
        for b in range(1,2*x,2):
            if gcd(x,b)>1:continue
            r=(x-b)%(2*x)
            g=head(r);y=r//g
            if y not in legal:continue
            children=set()
            for u in range(1+y%2,2*y,2):
                if gcd(y,u)>1:continue
                if y%2:
                    if any(not any((w*w+x*g*u)%p==0 for w in range(1,p))
                           for p in P if y%p==0):continue
                else:
                    m=gcd(8,2*y)
                    # Check every odd incoming dyadic denominator directly.
                    if any((z*(z+g*y)+x*g*(u-y))%m for z in range(1,m,2)):continue
                children.add((y,u))
            stride=min(part(y,2)*2,8)*(y//part(y,2))
            opts[x,r]={tuple(sorted((y,w) for yy,w in children if (w-u)%stride==0))
                       for _,u in children}
    old=None
    while old!=opts:
        old=opts
        used={e for a in opts.values() for s in a for e in s}
        opts={e:{s for s in a if all(j in old for j in s)} for e,a in old.items() if e in used and a}
    print('base',len(opts),sum(map(len,opts.values())),sum(len(s)>1 for a in opts.values() for s in a))
    initial=tuple(frozenset((a,cap[p]) for a in range(cap[p]) if a%p) for p in P)
    @cache
    def image(p,e,members):
        x,r=e;g=head(r);q=part(x,p)
        out=set()
        for a,m in members:
            if m<=q or (a+r)%q:continue
            # Compute the exact image precision via two finite differences.
            def numerator(t):return t*(t+r)
            d1=numerator(a+m)-numerator(a);d2=numerator(a+2*m)-numerator(a)
            L=min(cap[p],part(gcd(d1,d2),p)//q)
            b=(numerator(a)//q*pow(x*g//q,-1,L))%L
            if b%p:out.add((b,L))
        return frozenset(out)
    stack=set()
    @cache
    def depth(e,balls):
        key=(e,balls);assert key not in stack
        stack.add(key)
        d=0
        for s in opts[e]:
            j=min(s,key=lambda t:t[1]//head(t[1]))
            cc=tuple(image(p,j,b) for p,b in zip(P,balls))
            if all(cc):d=max(d,1+depth(j,cc))
        stack.remove(key)
        return d
    z=max((depth(e,initial) for e in opts if not e[1]%8),default=0)
    print('max edges',z,'states',depth.cache_info().currsize)
    return z

assert trial(140,4,130,[3,5,7,11,13])==6
assert trial(100,5,130,[3,5,7,11,13,17,19,23,29,31])==9
