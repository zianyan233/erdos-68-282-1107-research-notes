# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""For short actual words, certify pairs of all earlier-state supports using independent local tests."""
from math import isqrt,gcd
from fractions import Fraction as F
from collections import Counter
if not __debug__: raise RuntimeError()
C=Counter()
def vp(x,p):
    z=0
    while x%p==0:z+=1;x//=p
    return z
def signs(x,p):
    a,b=x.numerator,x.denominator
    u,v=vp(a,p),vp(b,p)
    return u-v,int(pow((a//p**u)*(b//p**v),(p-1)//2,p)!=1)
ps=[p for p in range(3,2000,2) if all(p%j for j in range(2,isqrt(p)+1))]
for q in [127,185,257,613]:
    for a in range(1,16*q//25):
        if gcd(a,q)>1:continue
        s=[F(a,q)]
        ns=[]
        while s[-1] and len(s)<=5:
            x=s[-1]
            n=max((ns[-1] if ns else 0)+1,1+isqrt((x.denominator-1)//x.numerator))
            if n>q*q:break
            ns.append(n);s.append(x-F(1,n*n))
        if not s[-1] or len(s)<=2:continue
        h=len(ns)
        rows=[]
        for p in ps:
            if q%p==0 or any(n%p==0 for n in ns):continue
            if all(x.numerator%p for x in s):continue
            V=[signs(x,p) for x in s]
            if sum(z for z,b in V)!=1:continue
            i=next(j for j,(z,b) in enumerate(V) if z)
            B=sum(b<<j for j,(z,b) in enumerate(V))
            rows.append((i,B,int(p%4==3),p))
        mask=(1<<h)-1
        C['words']+=1
        cut=[(u,b,p) for j,u,b,p in rows if j==h]
        if not cut:continue
        for I in range(1<<h):
            for J in range(I+1):
                D=I^J
                hit=any((b+(D&u).bit_count())%2 for u,b,p in cut)
                if hit:C['cut pivots']+=1
                for i,B,b,p in rows:
                    if i>=h-1 or (D>>i)&1==0:continue
                    K=I if ((J>>i)&1) else J
                    neg=((B&K).bit_count()+(B>>h))%2
                    r=s[h]
                    for j in range(h):
                        if K>>j&1:r/=s[j]
                    assert signs(r,p)==(0,neg)
                    if neg and not hit:C['added by earlier pivots']+=1;hit=True
                C['unresolved pairs']+=not hit
        for _,_,p in cut:
            for n in [p,p*p,ns[-1]+1,ns[-1]*p+1]:
                assert signs(abs(s[-1]-F(1,n*n)),p)[0]==-2*vp(n,p)
                C['deletions']+=1
assert C['added by earlier pivots'] and C['unresolved pairs']
print(C)
