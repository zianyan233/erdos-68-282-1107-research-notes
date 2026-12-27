# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Enumerate by (w,X,r,s,Y). No root-height cut. Keep all feasible parameter values."""
from math import gcd
from collections import Counter
if not __debug__:raise RuntimeError()
def divisors(x):
    v=[1];p=2
    while p*p<=x:
        if x%p==0:
            a=v[:]
            while x%p==0:
                a=[p*i for i in a];x//=p;v+=a
        p+=1
    return v if x==1 else v+[x*i for i in v]
def enum(w):
    C=Counter();rows=[]
    for X in range(1,7*w*w):
        for r in divisors(w):
            for s in divisors(w*X**3):
                if gcd(r,s)>1:continue
                Z=w*w*s//r;E=X*X+Z*Z
                for Y in range(1,3*w**3+X**2):
                    if E%Y:continue
                    C['divisors']+=1
                    n,rem=divmod((E//Y)**2+(Z//w)**2,X)
                    if rem or n<5:continue
                    m,rem=divmod(w*Y*((r*n)**2+s*s),E*r*r)
                    if rem or m<=n:continue
                    N,rem=divmod(n*m*r,s)
                    if rem or N<=m:continue
                    C['integer']+=1
                    a=(n*n+m*m)*r*r+s*s;q=(n*m*r)**2
                    g=gcd(a,q);a//=g;q//=g
                    if q//gcd(q,n*m)!=w:continue
                    if a*(n-1)**2>=q or (m-1)**2*s*s>=(2*m-1)*n*n*r*r:continue
                    assert X*q*r*r==w*w*n*(a*(n*n*r*r+s*s)-q*r*r)
                    rows.append((n,m,N,a,q,X,r,s,Y))
    assert len(set(row[:3] for row in rows))==len(rows)
    print(w,C,len(rows),sorted(rows)[:12])
    return sorted(rows)
if __name__=='__main__':
    for w in (1,2,3,4):enum(w)
