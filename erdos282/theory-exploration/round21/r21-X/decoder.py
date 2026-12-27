# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Recover local restrictions using the recent sum. Brute force per prime only on small test examples."""
from fractions import Fraction as F
from math import gcd,isqrt,prod
from collections import Counter
if not __debug__:raise RuntimeError("asserts required")
def factors(x):
    p=2
    while p*p<=x:
        e=0
        while x%p==0:x//=p;e+=1
        if e:yield p,e
        p+=1 if p==2 else 2
    if x>1:yield x,1
def val(x,p):
    assert x>0
    v=0
    while x%p==0:v+=1;x//=p
    return v
def check(old,roots,n,C):
    r=sum((F(1,m*m) for m in roots),F(0))
    a,b=r.numerator,r.denominator
    before=old-r; after=before-F(1,n*n)
    assert 0<after and before<F(1,(n-1)**2)
    k=(before.denominator*n*n//gcd(before.denominator,n*n))//after.denominator
    assert k>=1
    k>>=val(k,2)
    D=K=1
    for p,f in factors(k):
        e=val(n,p);B=val(old.denominator,p)
        g=max(0,min(f,2*e-B))
        if g:
            assert val(b,p)==2*e
            D*=p**e;K*=p**g
            C['retained']+=1
        if f>g:C['loss']+=1
        if f%2:continue
        d=f//2
        r1,r2=sorted([val(m,p) for m in roots]+[0,0],reverse=True)[:2]
        c=(B+1)//2;v=min(d,r2)
        u=min(d,e-max(c,r2)) if r1==e>max(c,r2) else 0
        assert d<=u+v+c
        if v:C['triple']+=1
        if u:
            m,=[m for m in roots if val(m,p)==e]
            assert p%4==1 and (m*m+n*n)%p**(2*(e+u))==0
            C['pair']+=1
    z=n//D
    assert K*old.denominator>=k and D*D%K==b%(D*D)==n%D==0
    assert gcd(z,D)==1 and (a*z*z+b//(D*D))%K==0
    C['windows']+=1
if __name__=='__main__':
    C=Counter()
    for den in range(26,1200):
        for num in range(1,den//25+1):
            if gcd(den,num)!=1:continue
            r=F(num,den);roots=[];states=[]
            for j in range(4):
                n=1+isqrt((r.denominator-1)//r.numerator)
                if r==F(1,n*n):break
                for x in range(j):check(states[x],roots[x:],n,C)
                states.append(r);roots.append(n);r-=F(1,n*n)
    assert all(C[k]>0 for k in ('loss','retained','triple','pair'))
    assert F(401,100)*F(100,149)**160<F(1,8*10**20)
    print('PASS',sorted(C.items()))
