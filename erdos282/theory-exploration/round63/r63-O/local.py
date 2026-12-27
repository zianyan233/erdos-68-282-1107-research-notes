# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Over-approximate the future of 4/B, 3|B. Keep sets of denominator residues
on separate prime powers and a single common height/cancellation history."""
from functools import lru_cache
from math import gcd
if not __debug__:raise RuntimeError()
primes=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
def mod(p):
    return {2:64,3:81,5:25,7:49}.get(p,p)
def start():
    return tuple(frozenset(i for i in range(mod(p)) if p>3 or i%p==3%p) for p in primes)
def part(n,p):
    v=1
    while n%p==0:v*=p;n//=p
    return v
@lru_cache(None)
def advance(p,a,y,g,S):
    M=mod(p);F=part(a*g,p);V=part(g,p);R=part(g*y,p)
    inv=pow(a*g//F,-1,M)
    out=set()
    for b in S:
        for t in range(b,b+M*F,M):
            if p==2 and ((t+g*y-a)%(2*F) or t%2==0):continue
            if p>2 and (t+g*y)%part(a,p):continue
            if gcd(R,t*t)!=V:continue
            k,h=divmod(t*(t+g*y),F)
            if h or (y%p==0 and k%p==0):continue
            out.add(k*inv%M)
    return frozenset(out)
@lru_cache(None)
def moves(a):
    return tuple((r//g,g) for r in range(2,2*a) if (a-r)%2 and gcd(a,r)==1
                 for g in range(1,r//2+1,2) if r%g==0 and r//g<=a+3)
def branch(a,s):
    for y,g in moves(a):
        ns=[]
        for p,S in zip(primes,s):
            T=advance(p,a,y,g,S)
            if not T:break
            ns.append(T)
        else:yield y,g,tuple(ns)
if __name__=='__main__':
    states={(4,start()):()}
    for i in range(18):
        states={(y,t):h+((y,g),) for (a,s),h in states.items() for y,g,t in branch(a,s)}
        print(i+1,len(states),sorted({a for a,s in states})[:20])
        if len(states)>5000:break
    print('other',next((h for h in states.values() if any(b!=4+3*j for j,(b,g) in enumerate(h,1))),None))
