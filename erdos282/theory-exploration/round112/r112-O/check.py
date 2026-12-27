# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Two finite exit gates for the failed simultaneous algebraic-digit design."""
from fractions import Fraction as F
from math import gcd
if not __debug__:raise RuntimeError

def low():
    L=[(x,r,y,r//y) for x in range(2,16)
       for r in range(1+x%2,2*x,2) if gcd(x,r)==1
       for y in range(2,16) if not r%y and r//y%2]
    G={t:set() for t in L}
    for t in L:
        x,r,y,g=t
        for u in L:
            if y!=u[0]:continue
            if any((w*w+x*g*u[1])%(2*y)==0 for w in range(x%2,2*y,2)):
                G[t].add(u)
    from functools import lru_cache
    P=[(2,64),(3,81),(5,25),(7,49),(11,11),(13,13)]
    @lru_cache(None)
    def transfer(t,p,m,A):
        x,r,y,g=t
        u=1
        while g%(p*u)==0:u*=p
        inv=pow(g//u,-1,m)
        out=set()
        for d in range(m*u):
            b=x*d-r
            if p==2 and (not d%2 or not b%2):continue
            if b%m not in A or (not b%p and not x%p):continue
            if b*d%u or (not y%p and b*d%(u*p)==0):continue
            out.add(b*d//u*inv%m)
        return frozenset(out)
    states={(t,tuple(frozenset(range(m)) for p,m in P)) for t in L}
    counts=[]
    while states:
        counts.append(len(states))
        E=set()
        for t,A in states:
            C=tuple(transfer(t,p,m,J) for (p,m),J in zip(P,A))
            if all(C):E.update((u,C) for u in G[t])
        states=E
        assert len(counts)<=16
    assert len(counts)==16
    print('successive low row counts',counts+[len(states)])

def quadratic():
    choices=[]
    for d in range(1,64):
        if any(d%(p*p)==0 for p in range(2,9)):continue
        C=[(t,s) for t in range(-7,8) for s in range(-7,8)
           if s and not (t*t+d*s*s)%4 and t*t+d*s*s<64]
        for t,s in C:
            if not t or s<0:continue
            for a,b in C:
                u=F(s+b,t*s)
                v=F(t+a,2)-u*F(t*t-d*s*s,4)
                if u<=F(1,2) or not 0<v<2:continue
                r=1/u;x=r.denominator;y=v.denominator
                if min(x,y)<2 or not (x+y)%2:continue
                if r.numerator%y or (r.numerator//y)%2==0:continue
                choices.append((x,y,d,t,s,a,b,r,v))
    assert len(choices)==19
    print('allowed nonpure one-step tuples',len(choices),'head pairs',sorted(set((x,y) for x,y,*_ in choices)))
    assert all(x<=5 and y<=8 for x,y,*_ in choices)
if __name__=='__main__':low();quadratic()
