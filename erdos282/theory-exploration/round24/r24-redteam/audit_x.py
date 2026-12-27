# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Actual reduced rational iteration, no step chosen by the halving formula."""
from fractions import Fraction as F
from math import isqrt,gcd
if not __debug__: raise RuntimeError("asserts required")
def root(R):
    t=1/R
    x=isqrt(t.numerator//t.denominator)
    assert x*x<t
    return x+1
def test(r,h):
    R=F(1,r*r-16*h*h)
    L=[]
    for j in range(6):
        n=root(R)
        L.append((n,n*n-1/R,R.numerator))
        R-=F(1,n*n)
    assert [t[1] for t in L[:3]]==[16*h*h,4*h*h,h*h]
    n=L[2][0];m,H,a=L[3];u,_,A=L[4]
    assert n>97*h**5
    q=F(n*n,h).denominator
    assert a==q*q
    if h==1:
        y=n**3-(n-1)//2
        assert m==n*n and H==n*n and y==u
        assert L[5][2]*4*16**4>=4*n*n-3*n+1
        return 'one'
    assert 2*m*h>2*n*n-h*h
    assert H>=F(m,q) and A*h**8*q**7>=m and (u-1)**2<=m**3*q
    return 'den' if q>1 else 'int'
cases=[(4*h*t,h) for h in range(1,80,2) for t in range(2*h+1,2*h+17)]
for p in [3,5,7,11,13,17,19]:
    h=p**8
    for j in (1,2):
        r=4*(h//(p**j))*(p**11+1)
        cases.append((r,h))
results=[test(r,h) for r,h in cases]
assert set(results)=={'one','den','int'}
print('PASS direct rationals',[(x,results.count(x)) for x in sorted(set(results))])
# Independent modular check using undivided equations; do not prescribe O sources.
V={(n,h) for n in range(7) for h in range(7) if n*h%7 and pow(n*n-h*h,3,7)==1}
paths={(v,False) for v in V}
for _ in range(4):
    paths={((m,k),not c) for (n,h),d in paths for m,k in V for c in (0,1)
           if (not d or c) and (2*h*m-2*n*n+h*h-c*h)%7==0 and
           (4*k*k-4*c*m-h*h+c)%7==0 and (c or (2*k-h)%7==0)}
assert not paths
print("PASS independent polynomial test")
