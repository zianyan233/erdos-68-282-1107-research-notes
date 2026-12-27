# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Direct exact terminal words, including the dyadic boundary f=0, h>=2."""
from fractions import Fraction as F
from math import prod,isqrt,lcm
from collections import Counter
if not __debug__:raise RuntimeError()
def factor(n):
    out={};p=2
    while p*p<=n:
        while n%p==0:n//=p;out[p]=out.get(p,0)+1
        p+=1
    if n>1:out[n]=1
    return out
C=Counter()
def check(ns):
    x=sum(F(1,n*n) for n in ns)
    if x>=F(1,16):return
    a=x
    for n in ns:
        if n!=isqrt((a.denominator-1)//a.numerator)+1:return
        a-=F(1,n*n)
    assert a==0
    q=x.denominator
    N=ns[-1];W=prod(ns[:-1])
    L=lcm(*ns)
    fs=[factor(n) for n in ns]
    sL=sN=Q0=Qs=1
    for p in set().union(*fs):
        h=max(f.get(p,0) for f in fs);r=0
        while q%p==0:q//=p;r+=1
        if p%4==1:
            sL*=p**h;sN*=p**fs[-1].get(p,0)
            Qs*=p**((r+1)//2)
            if r%2==0:Q0*=p**(r//2)
        elif p==2 or r%2==0:Q0*=p**r
    assert q==1
    h=max(f.get(2,0) for f in fs)
    T=2**max(0,2*h-1) if x.denominator%2 else 1
    A=(L//sL)//(N//sN)
    assert sL%Qs==0 and Q0*W*N%(sL**2*(L//sL)**3*T)==0
    assert F(N**2,W)*sL**2*A**3*T<=Q0*sN**3
    assert F(N**2,W)==ns[0]**2*prod(F(v*v,u**3) for u,v in zip(ns,ns[1:]))
    C['words']+=1
    C['no Q0']+=int(Q0==1)
    C['tight no Q0']+=int(Q0==1 and W*N==sL**2*(L//sL)**3*T)
    C['T>1']+=int(T>1)
    C['Q_s>1']+=int(Qs>1)
    C['cannot omit Q0']+=int(W*N%(sL**2*(L//sL)**3*T)!=0)
    if h>=2 and T>1:
        C['high dyadic']+=1
        assert sum(f.get(2,0) for f in fs)>=5*h-1
for n in range(5,22):
    for u in range(n+1,6*n):
        for w in range(u+1,8*u,7):
            check([n,u,w])
# Four maxima at order two and one at order one. Select odd units to kill mod 16.
for a in (5,7,9,11):
    for b in range(1,32,2):
        check([2*a,4*19,4*211,4*5001,4*(1000001+2*b)])
for n in range(5,17):
    for u in range(21,150,2):
        for v in range(501,610,4):
            check([2*n,2*u,2*v,2*40001])
for a,q,ns in [(3,65,[5,13,65]),(1,451,[22,82,638,26158]),
               (4,451,[11,41,319,13079]),(49,1695,[6,30,226,3390])]:
    assert sum(F(1,n*n) for n in ns)==F(a,q)
    check(ns)
assert C['no Q0']>=4 and C['tight no Q0']
assert C['high dyadic'] and C['cannot omit Q0'] and C['Q_s>1']
print(C)
