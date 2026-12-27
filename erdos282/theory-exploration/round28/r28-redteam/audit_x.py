# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Generate resonant and halving chains via actual Fraction subtractions.
Test d' divides scaled constant squared, not just L divides a multiple of B^4."""
from fractions import Fraction as F
from math import isqrt,gcd,lcm
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def root(R):
    v=isqrt(R.denominator//R.numerator)
    assert v*v*R<1
    return v+1
def row(R):
    n=root(R)
    R1=R-F(1,n*n)
    m=root(R1)
    R2=R1-F(1,m*m)
    h2=n*n-1/R
    h=F(isqrt(h2.numerator),isqrt(h2.denominator))
    assert h*h==h2
    c=2*m-2*n*n/h+h
    D=R1.numerator
    A=(4*D*c).denominator
    B=A*D*(h*h-c*c)
    assert B.denominator==1
    d=gcd(R1.denominator,m*m)
    k=lcm(R1.denominator,m*m)//R2.denominator
    assert d%k==0 and B.numerator**2%d==0
    assert d*d==D*(m*m-1/R1)*(d//k)/R2.numerator
    if not c:
        d0=gcd(R.denominator,n*n)
        k0=lcm(R.denominator,n*n)//R1.denominator
        assert 2*d0*isqrt(R2.numerator)>=h*k0
        assert m*m-1/R1==h*h/4
    return c,R1
for q in range(1,15):
    for p in range(1,2*q):
        if gcd(p,q)>1:continue
        h=F(p,q)
        for n in range(6*p,91*p,p):
            R=1/(n*n-h*h)
            c,S=row(R)
            assert c==h
            j,T=row(S)
            if j:
                K=root(T)**2-1/T
                assert 4*h*h*K==4*j*n**3+h*h*(n-j)**2
                C['cubic collision' if j==h else 'cubic plain']+=1
            else:
                t=n//2
                s,U=row(T)
                if not s:C['DD']+=1;continue
                assert s>0 and 2*t==n
                K=root(U)**2-1/U
                assert 4*h**4*K==4*s*t*(8*t*t-h*h)**2+h**4*(t-s)**2
                C['quintic collision' if h==2*s else 'quintic plain']+=1
for t in range(2,18):
    for z in range(1,10):
        h=2*t*t*z
        n=(h//t)*(h*t+1)
        c,S=row(F(1,n*n-h*h))
        assert c==0
        d,T=row(S)
        C['after D, nonzero' if d else 'after D, zero']+=1
assert all(C[k] for k in ('DD','quintic plain','cubic plain','cubic collision','after D, nonzero'))
print('PASS actual strict rational samples',sorted(C.items()))
