# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Actual words: no congruence model. Check pivot rows against the whole rational cube."""
from math import gcd,isqrt
from collections import Counter
from fractions import Fraction as F
if not __debug__: raise RuntimeError()
ps=[p for p in range(3,350,2) if all(p%j for j in range(2,isqrt(p)+1))]
def rank(columns):
    basis={}
    for z in columns:
        while z:
            i=z.bit_length()
            if i not in basis:basis[i]=z;break
            z^=basis[i]
    return len(basis)
def word(a,q):
    s=F(a,q)
    ns=[]
    while s:
        n=max(isqrt((s.denominator-1)//s.numerator)+1,ns[-1]+1 if ns else 1)
        if n>q:break
        ns.append(n);s-=F(1,n*n)
    return ns,s
C=Counter()
for q in (31,49,64,97,125,211):
    for a in range(1,q*16//25+1):
        if gcd(a,q)!=1:continue
        for x in (a,a+q):
            ns,s=word(x,q)
            if not s:C['terminated']+=1;continue
            if len(ns)>9:C['long skipped']+=1;continue
            C['alive']+=1
            vals=[F(x,q)]
            for n in ns:vals+=[v-F(1,n*n) for v in vals]
            assert vals[-1]==s and min(vals)==s
            C['duplicates']+=len(vals)-len(set(vals))
            rows=list(dict.fromkeys(vals))
            C['rows']+=len(rows)
            piv=[set(),set()];mat=[[],[]]
            for p in ps:
                if q%p==0 or any(n%p==0 for n in ns):continue
                hit=[i for i,v in enumerate(rows) if not v.numerator%p]
                col=0
                for i in hit:
                    u=rows[i].numerator
                    while u%p==0:col^=1<<i;u//=p
                for b in range(1+int(p%4==3)):
                    mat[b].append(col)
                    if len(hit)==1 and rows[hit[0]].numerator%(p*p):
                        piv[b].add(hit[0])
                        assert col==1<<hit[0]
                    elif len(hit)>1:C['collisions']+=1
            assert piv[1]<=piv[0]
            for b in (0,1):
                assert rank(mat[b])>=len(piv[b])
                C[('pivots',b)]+=len(piv[b])
                C[('full',b)]+=int(len(piv[b])==len(rows))
            for i in piv[0]:
                f=rows[i]
                assert isqrt(f.numerator)**2!=f.numerator or isqrt(f.denominator)**2!=f.denominator
assert C['terminated'] and C['collisions'] and C[('pivots',1)]
print(C)
