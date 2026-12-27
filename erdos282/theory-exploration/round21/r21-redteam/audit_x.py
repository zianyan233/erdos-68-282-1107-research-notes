# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Construct greedy collisions backwards; invert the decoder from just a prefix."""
from math import gcd,isqrt,lcm
from fractions import Fraction
if not __debug__:raise RuntimeError("asserts required")
def v(n,p):
    assert n>0
    s=0
    while n%p==0:s+=1;n//=p
    return s
def block(p,e,h):
    q=p**(2*e)
    u=next(x for x in range(1,q) if (x*x*(h-1)+1)%q==0)
    return [(p**e,1,q)]*(h-1)+[(p**e,u,q)]
def forge(rows):
    roots=[]
    for base,u,q in rows:
        y=max(12,2*roots[-1]**2 if roots else 12)
        roots.append(base*(q*(y//(q*base)+1)+u))
    n=roots[-1]
    residual=Fraction(1,30*n**4+1)
    r=sum((Fraction(1,x*x) for x in roots),residual)
    for x in roots:
        assert (x-1)**2*r<1<x*x*r
        r-=Fraction(1,x*x)
    assert r==residual
    return roots
for p,h in [(3,3),(5,2),(7,3),(13,2),(17,2)]:
    # If two repeated unit residues cannot cancel with one more unit, vary one.
    def gen(e):
        q=p**(2*e)
        if h==2 or p==3:return block(p,e,h)
        for t in range(1,p):
            for u in range(1,q):
                if (t*t*u*u+u*u+t*t)%q==0:
                    return [(p**e,z,q) for z in [1,t,u]]
        raise AssertionError
    for high in (False,True):
        roots=forge((gen(2) if high else [])+gen(1))
        n=roots[-1]
        A=sum((Fraction(1,x*x) for x in roots[:-1]),Fraction())
        assert v(A.denominator,p)==2
        assert v(sum((Fraction(1,x*x) for x in roots),Fraction()).denominator,p)==0
        res=[z for z in range(p**3) if v(z or 1,p)==1 and
             (A.numerator*(z//p)**2+A.denominator//(p*p))%(p*p)==0]
        assert len(res)==2 and n%(p**3) in res
        if high:assert max(v(x,p) for x in roots[:-1])>v(n,p)
        if p==3:assert sum(x*x%(p**4)==(-n*n)%(p**4) for x in roots[:-1])==0
print("PASS: 10 constructed strict runs; inert triples, higher-order cancellations, two residues modulo p^3")
# Exhaust the order allocation without building any rational seed.
count=0
for e in range(1,11):
 for d in range(1,e+1):
  for b in range(25):
   for r1 in range(13):
    for r2 in range(r1+1):
     if b<2*e and (r1<e or r1>max(e,r2)):continue
     u=min(d,max(0,e-max((b+1)//2,r2))) if r1==e else 0
     assert min(d,r2)+u+(b+1)//2>=d
     count+=1
print("PASS: admissible order tuples",count)
