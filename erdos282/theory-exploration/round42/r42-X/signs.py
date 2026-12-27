# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test the prefix and late-tail sign transitions on actual greedy words."""
from fractions import Fraction as F
from math import gcd,isqrt,prod
from collections import Counter
if not __debug__:raise RuntimeError()
def sign(x,p):
    a=x.numerator;b=x.denominator
    if not a:return 0
    while a%p==0:a//=p
    while b%p==0:b//=p
    u=pow(a*pow(b,-1,p),(p-1)//2,p)
    assert u in (1,p-1)
    return 1 if u==1 else -1
def rank(vs):
    piv={}
    for v in vs:
        while v:
            k=v.bit_length()
            if k in piv:v^=piv[k]
            else:piv[k]=v;break
    return len(piv)
C=Counter()
primes=[3,7,11,19,23,31,43,47,59,67,71,79,83,103,107,127]
for q in (256,1009,2601,4096,5003,9323):
    for a in range(1,q*16//25+1):
        if gcd(a,q)!=1:continue
        S=F(a,q);states=[];roots=[]
        while S:
            n=max((roots[-1] if roots else 1)+1,isqrt((S.denominator-1)//S.numerator)+1)
            if n>q*q:break
            roots.append(n);states.append(S)
            S-=F(1,n*n)
        if S:states.append(S)
        cols=[]
        for i,n in enumerate(roots):
            ps=[p for p in primes if q%p and n%p==0 and n%(p*p) and sum(m%p==0 for m in roots)==1]
            for p in ps:
                assert all(sign(s,p)==-1 for s in states[i+1:])
            for u in ps:
                v=next((p for p in ps if sign(states[i],p)!=sign(states[i],u)),None)
                if v:
                    word=sum((sign(s,u)!=sign(s,v))<<j for j,s in enumerate(states))
                    assert word.bit_length()==i+1
                    cols.append(word);break
        assert rank(cols)==len(cols)
        C['starts']+=1
        C['pivots']+=len(cols)
        C['multiple']+=int(len(cols)>1)
print(C)
