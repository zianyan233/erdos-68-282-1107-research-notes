# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent local subtraction model; counterexamples at the boundaries."""
from fractions import Fraction as F
from math import gcd,isqrt
if not __debug__:raise RuntimeError('assertions required')
def v(n,p):
    assert n
    k=0
    while n%p==0:n//=p;k+=1
    return k
def state(x,p):
    k=v(x.denominator,p)
    unit=x.numerator*pow(x.denominator//(p**k),-1,p)%p
    return k,k if k>0 and k%2==0 and unit in {z*z%p for z in range(1,p)} else 0
cases=0
for p in (3,7,11,19):
    for b in range(9):
        for e in range(5):
            for a in range(1,2*p):
                if a%p==0:continue
                for r in range(1,p):
                    x=F(a,p**b)
                    y=x-F(1,(p**e*r)**2)
                    if not y:continue
                    B,L=state(x,p);D,N=state(y,p)
                    pay=max(B,2*e)-D
                    charge=B if B==2*e and not pay and not L and N else 0
                    assert N+pay<=L+charge and charge+pay<=min(B,2*e)
                    cases+=1
def strict(roots,z):
    rem=sum((F(1,n*n) for n in roots),z)
    history=[rem]
    for n in roots:
        assert (n-1)**2*rem<1<n*n*rem
        rem-=F(1,n*n)
        history.append(rem)
    return history
# At a split prime a strict rise alone can create a usable order.
s=strict([5,160],F(1,160**4+1))
assert state(s[0],5)==(0,0) and state(s[1],5)==(2,2)
# At 3, generate leading units -1 then -2, then cancel both digits.
r=next([12,120,n] for n in range(120003,120100,3) if n%9 and sum((F(9,x*x) for x in (12,120,n)),F(0)).numerator%9==0)
t=strict(r,F(1,r[-1]**4+1))
assert [state(x,3) for x in t]==[(0,0),(2,0),(2,2),(0,0)]
print("PASS: local cases",cases,"strict inert rise/switch/payment",r,"split exception",s[0])
# One charge funds two drops of two orders each: -1/9^2 -1/9^2 -1/(9u)^2 -1/(3v)^2.
# Build from a tiny tail and require strict growth; pick u,v with a zero sum modulo 81.
u=next(u for u in range(1,81) if u%3 and (2+pow(u,-2,81)+9)%81==0)
r=[]
for m,res in [(9,1),(9,1),(9,u),(3,1)]:
    r.append(m*(81*(r[-1]**2 if r else 1)+res))
hist=strict(r,F(1,r[-1]**4+1))
assert [state(x,3) for x in hist]==[(0,0),(4,0),(4,4),(2,2),(0,0)]
print("PASS: one four-level supply funds two successive two-level drops; initial stock required on suffix")
