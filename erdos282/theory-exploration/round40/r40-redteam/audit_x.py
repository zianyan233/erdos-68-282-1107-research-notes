# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Verify the global square budget on actual greedy words and on general sums."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt,prod
from collections import Counter
from random import Random
if not __debug__:raise RuntimeError()
rng=Random(401)
C=Counter()
def fac(n):
    v=Counter();p=2
    while p*p<=n:
        while n%p==0:n//=p;v[p]+=1
        p+=1
    if n>1:v[n]+=1
    return v
factors=[fac(i) for i in range(1,1001)]
def check(word):
    Z=F(0);greedy=True
    for n in word[::-1]:
        Z+=F(1,n*n)
        if Z*(n-1)**2>=1:greedy=False
    q=Z.denominator;G=1;S=Z
    for n in word[:-1]:
        T=S-F(1,n*n)
        loss,rem=divmod(S.denominator*n*n,T.denominator)
        assert not rem
        G*=loss;S=T
    assert G*word[-1]**2==q*prod(word[:-1])**2
    C['words']+=1
    if greedy:C['ordinary']+=1
    D=1;J=1;q0=q
    for p in sorted(set().union(*(factors[n-1] for n in word))):
        f=0
        while q0%p==0:f+=1;q0//=p
        orders=[factors[n-1][p] for n in word]
        m=max(orders)
        assert 2*m>=f
        if f%2:
            D*=p**(f+(f+1 if p%4==3 else 0))
            if p%4==3:C['odd inert']+=1
        if f<2*m:
            assert orders.count(m)>=2+(p%4==3)
            if p%4==3:C['inert triple']+=1
        if p%4==3 and f==0:
            J*=p**(2*max(orders[:-1],default=0))
    assert q0==1 and G%(D*J)==0
    if G==D:C['equal']+=1
for k in range(1,6):
    for w in combinations(range(2,20),k):check(w)
for i in range(3000):
    check(sorted(rng.sample(range(2,1000),rng.randrange(2,11))))
for a in range(4,12):
    for b in range(a+1,60):
        for c in range(65,990,41):check((a,b,c))
assert sum(F(1,n*n) for n in (5,13,910))==F(9,196)
print(C)
