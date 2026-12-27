# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Actual words: compare the surviving parity rank with the rank after adding a finite deletion sample."""
from fractions import Fraction as F
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def rank(vals):
    B={}
    for v in vals:
        while v:
            j=v.bit_length()
            if j not in B:B[j]=v;break
            v^=B[j]
    return len(B)
P=[p for p in range(3,400,2) if all(p%i for i in range(2,isqrt(p)+1))]
def ordp(x,p):
    assert x
    r=0
    while x%p==0:r+=1;x//=p
    return r
def column(x,ps):
    return sum(((ordp(x.numerator,p)-ordp(x.denominator,p))%2)<<j for j,p in enumerate(ps))
for q in (31,59,83,121,157):
    for a in range(1,16*q//25+1):
        if gcd(a,q)>1:continue
        for A in (a,q+a):
            s=F(A,q);ns=[]
            while s:
                n=max(isqrt((s.denominator-1)//s.numerator)+1,ns[-1]+1 if ns else 1)
                if n>q:break
                s-=F(1,n*n);ns.append(n)
            if not s or len(ns)>9:continue
            C['words']+=1
            rows=[s]
            for n in ns:rows+=[x+F(1,n*n) for x in rows]
            rows=sorted(set(rows))
            assert rows[-1]==F(A,q)
            for m in [1,4]:
                ps=[p for p in P if (p-3)%m==0 and q%p and all(n%p for n in ns)]
                n0=isqrt(s.denominator//s.numerator)+1
                W=[s-F(1,n*n) for n in [n0,n0+1,n0*n0,*[p*n0 for p in ps[:5]]]]
                assert min(W)>0
                piv=set()
                for p in ps:
                    hits=[i for i,x in enumerate(rows) if not x.numerator%p]
                    if len(hits)!=1:continue
                    i=hits[0]
                    if ordp(rows[i].numerator,p)!=1:continue
                    if pow(s.numerator*s.denominator,(p-1)//2,p)==1:continue
                    for x in W:assert ordp(x.numerator,p)%2==ordp(x.denominator,p)%2
                    piv.add(i)
                left=[column(x,ps) for x in W]
                right=[column(x,ps) for x in rows]
                delta=rank(left+right)-rank(left)
                assert delta>=len(piv)
                C['rank gains']+=delta
                C['private rows']+=len(piv)
                C['rows tested']+=len(rows)
print(C)
