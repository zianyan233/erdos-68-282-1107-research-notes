# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Complete finite table for q|nm and N|nm, no external bound on q,n,m,N."""
from math import gcd,isqrt,prod
from fractions import Fraction
from collections import Counter
if not __debug__:raise RuntimeError()
def divisors(x):
    ds=[1]
    for p in (2,3,5):
        if x%p:continue
        old=ds[:];t=1
        while x%p==0:
            x//=p;t*=p;ds.extend(t*v for v in old)
    assert x==1
    return sorted(ds)
def squarefree(q):return all(q%(i*i) for i in range(2,isqrt(q)+1))
stats=Counter();rows=[]
for J in range(1,7):
    for k in divisors(J):
        j=J//k
        for s in divisors(k*J**12):
            for l in range(1,J*J+4):
                for g in range(1,(J*J+3)//l+1):
                    stats['tuples']+=1
                    h,r=divmod(s*s+J*J,l*l*g)
                    if r:continue
                    a,r=divmod(h+g,j*k*k)
                    if r or not a:continue
                    A=a*h*l*l-j;B=a*A*k*k-h
                    assert j*k*k*A==h*h*l*l+s*s
                    assert J*J*B==h**3*l*l+(2*h+g)*s*s
                    n=A*k;m=B*l;q=A*B
                    if n<5 or m<=n or gcd(a,q)!=1 or gcd(n,q)!=A or n*m%s:continue
                    N=n*m//s
                    if N<=m:continue
                    R=Fraction(a,q)
                    for x in (n,m,N):
                        if not Fraction(1,x*x)<=R<Fraction(1,(x-1)**2):break
                        R-=Fraction(1,x*x)
                    else:
                        assert R==0 and q>0 and n*m%q==0
                        rows.append((a,q,n,m,N,squarefree(q)))
print(stats,sorted(rows))
assert len(rows)==len(set(rows))
