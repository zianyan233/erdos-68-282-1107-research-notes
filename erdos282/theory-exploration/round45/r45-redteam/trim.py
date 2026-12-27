# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact rational terminal sums: compare prime-power layers with order trimming on every subword."""
from math import gcd,lcm,prod,isqrt
from fractions import Fraction as F
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def factor(n):
    p=2;out={}
    while p*p<=n:
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
        p+=1
    if n>1:out[n]=1
    return out
def check(ns,greedy):
    s=sum(F(1,n*n) for n in ns)
    if greedy:
        a=s
        for n in ns:
            assert max(1,isqrt((a.denominator-1)//a.numerator)+1)==n
            a-=F(1,n*n)
    q=s.denominator
    qf=factor(q);L=lcm(*ns);lf=factor(L)
    Q0=prod(p**(v//2 if p%4==1 else v) for p,v in qf.items() if p==2 or not v%2)
    T=1 if not q%2 else 2**max(0,2*lf.get(2,0)-1)
    sL=prod(p**v for p,v in lf.items() if p%4==1)
    U,rem=divmod(Q0*prod(ns),T*sL**2*(L//sL)**3)
    assert not rem
    for mask in range(1,1<<len(ns)):
        B=1
        for p,h in lf.items():
            z=5 if p==2 else 2 if p%4==1 else 3
            w=[n for i,n in enumerate(ns) if mask>>i&1]
            power=sum(max(0,sum(n%(p**a)==0 for n in w)-z) for a in range(1,h+1))
            orders=[sum(n%(p**a)==0 for a in range(1,h+1)) for n in w]
            assert power==sum(sorted(orders)[:-z])
            B*=p**power
        assert U%B==0
        C['masks']+=1;C['nontrivial']+=int(B>1)
        C['greedy nontrivial']+=int(B>1 and greedy)
    C['words']+=1
for w in ([5,13,65],[11,41,319,13079],[6,30,226,3390],[5,15,50,375,6000],
          [6,15,45,225,3000],[6,18,54,324,5832,450000]):
    check(w,True)
for p in (2,3,5,7):
    for a,b,c in product(range(1,4),repeat=3):
        check([p**a,3*p**b,7*p**c,9*p,11*p*p,13*p**3],False)
assert C['greedy nontrivial']
print(C)
