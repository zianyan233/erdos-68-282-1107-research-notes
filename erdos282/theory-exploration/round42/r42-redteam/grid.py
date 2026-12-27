# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Actual-grid tests of valuation certificates and square-class dependence, both windows."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
ps=[p for p in range(3,370,4) if all(p%d for d in range(2,isqrt(p)+1))]
C=Counter()
def val(x,p):
    a=x.numerator;b=x.denominator;e=0
    if not a:raise ValueError()
    while a%p==0:a//=p;e+=1
    while b%p==0:b//=p;e-=1
    return e
def rank(M):
    rows={}
    for r in M:
        v=sum((e%2)<<j for j,e in enumerate(r))
        while v:
            k=v.bit_length()
            if k not in rows:rows[k]=v;break
            v^=rows[k]
    return len(rows)
for q in (37,64,125,169,243,257,625,1009):
    for a in range(1,q*16//25+1):
        if gcd(a,q)!=1:continue
        for up in (0,1):
            S=F(a,q)+up
            h=[];w=[];cut=None
            for i in range(80):
                if not S:break
                n=max((w[-1] if w else 0)+1,isqrt((S.denominator-1)//S.numerator)+1)
                if n**3>q and cut is None:cut=i
                if cut is not None and i>=cut+2:break
                h.append(S);w.append(n)
                S-=F(1,n*n)
            C['words']+=1
            if not S or cut is None:
                C['short']+=1;continue
            h.append(S)
            assert h[0]==F(a,q)+up and all(h[i]-h[i+1]==F(1,z*z) for i,z in enumerate(w))
            M=[];private=set();jroot=set()
            for p in ps:
                if q%p==0:continue
                # Compute orders on reduced states without using the prefix formulas.
                R=[val(s,p) for s in h];W=[val(n,p) for n in w]
                M.append(R+W[cut:])
                if sum(W)==0 and R.count(0)==len(R)-1 and 1 in R:
                    i=R.index(1);private.add(i)
                    assert all(v==int(i==j) for j,v in enumerate(R))
                    C['state primes']+=1
                if sum(W)==1 and 1 in W[cut:]:
                    j=W.index(1)
                    if all(v==0 for v in R[:j+1]):
                        assert all(v==-2 for v in R[j+1:])
                        jroot.add(j)
                        C['root primes']+=1
            assert rank(M)>=len(private)+len(jroot)
            C['full certificate']+=int(len(private)+len(jroot)==len(h)+2)
            C['full rank at tested primes']+=int(rank(M)==len(h)+2)
            C['square start']+=int(isqrt(h[0].numerator)**2==h[0].numerator and isqrt(q)**2==q)
assert C['state primes'] and C['root primes'] and C['square start']
print(C)
