# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite checks of separate local conditions, not existence of a DOD packet."""
from math import gcd,isqrt
from fractions import Fraction
if not __debug__:raise RuntimeError('assertions required')
def order(a,p):
    assert a
    i=0
    while a%p==0:a//=p;i+=1
    return i

counts=[0,0,0];support=[set() for _ in counts]
# Fix h=+/-1+p*w, and solve n^2=h(H^2-A^2) mod p^3 when H=0 mod p^2.
# Independent stage solves r^2=2h(n+h) mod p^3 using digit lifting.
def roots(u,p):
    live=[i for i in range(p) if (i*i-u)%p==0]
    for d in (p,p*p):
        live=[x+d*j for x in live for j in range(p) if ((x+d*j)**2-u)%(p*d)==0]
    return live
for p in range(3,48,2):
    if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
    for w in (2,4):
        for sign in (1,-1):
            h=sign+p*w;A=(h-1)//2
            for n in roots(-h*A*A,p):
                for r in roots(2*h*(n+h),p):
                    if sign==1:
                        assert n%p==0 and p%8==1
                        i=0
                    elif r%p==0:
                        assert p%4==1 and (n+h)%(p*p)==0
                        i=1
                    else:
                        assert (n-h)%(p*p)==0 and (r*r-4*h*h)%(p*p)==0
                        i=2
                    counts[i]+=1;support[i].add(p)
assert all(counts)
print('PASS local A, B-zero, B-unit',counts,[sorted(s) for s in support])

# Take actual first D inputs; test s^4 | h iff n^2/h integral.
groups=[0,0];origins=0
for h in range(3,1000,2):
    for r in range(2*h*h+2,2*h*h+5001,2):
        if r*r%(2*h):continue
        n=r*r//(2*h)-h
        s=Fraction(r,2*h).denominator
        assert (n*n%h==0)==(h%s**4==0)
        groups[n*n%h==0]+=1
        if n*n%h:continue
        origins+=s>1
        A=(h-1)//2
        A0=A//gcd(A,n)
        d=gcd(n,A)
        assert (r*r-2*h*h)%d==0
        for p in (3,5,11,13,19,29):
            if A%p==0:assert A0%p==0 and n%p
assert all(groups) and origins
print('PASS first D fails/passes square-denominator test',groups,'nontrivial s',origins)
