# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Verify the permutation congruence directly on unreduced root sums."""
from collections import Counter
from fractions import Fraction
from itertools import combinations,permutations
from math import gcd,lcm


def factors(z):
    p=2
    while p*p<=z:
        if z%p==0:
            yield p
            while z%p==0:z//=p
        p+=1
    if z>1:yield z


def val(x,p):
    v=0
    while x%p==0:
        v+=1
        x//=p
    return v


def word(roots,stats):
    r=len(roots)
    terms=[Fraction(1,x*x) for x in roots]
    q=sum(terms).denominator
    L=lcm(*roots)
    layers=[]
    product=1
    for p in factors(L):
        v=[val(x,p) for x in roots]
        t=val(q,p)
        for j in range(1,max(v)+1):
            S=tuple(i for i in range(r) if v[i]>=j)
            gain=min(2,max(0,2*j-t))
            if gain:assert len(S)>=2
            layers.append((p,j,S,gain,tuple(v)))
            product*=p**gain
    assert product*q==L*L
    for order in permutations(range(r)):
        M=1
        S=Fraction(0)
        seen=set()
        mod={i:1 for i in range(r)}
        first={i:1 for i in range(r)}
        for p,j,ind,g,v in layers:
            i=min(ind,key=order.index)
            first[i]*=p
            if not g:continue
            k=max(ind,key=order.index)
            mod[k]*=p**g
            if v[k]<max(v):stats['last below global maximum']+=1
        for i in order:
            n=roots[i]
            assert n//gcd(M,n)==first[i]
            old=1
            for p in seen:
                old*=p**val(n,p)
            fresh=n//old
            assert first[i]%fresh==0
            c=mod[i]
            assert M*M%c==0
            if c>1:
                A=S*old*old
                assert gcd(A.numerator*A.denominator*fresh,c)==1
                assert (A.numerator*fresh*fresh+A.denominator)%c==0
                stats['unit congruence']+=1
                stats['composite supports']+=len(list(factors(c)))>1
            seen.update(factors(n))
            M=lcm(M,n)
            S+=terms[i]
        stats['orders']+=1
    stats['words']+=1


def examples():
    stats=Counter()
    for roots in combinations(range(2,17),4):
        word(roots,stats)
    for b in (32,93,218,407):
        word((5,25,25*b,7),stats)
        word((5,25,25*b,7,13),stats)
    for roots in [(65,1105,2,13,17),(5,10,13,26,65),(2,3,5,10,15,30)]:
        word(roots,stats)
    print(dict(stats))
    assert stats['last below global maximum'] and stats['composite supports']


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions must be enabled')
    examples()
